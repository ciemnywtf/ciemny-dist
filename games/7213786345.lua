local StrToNumber = tonumber;
local Byte = string.byte;
local Char = string.char;
local Sub = string.sub;
local Subg = string.gsub;
local Rep = string.rep;
local Concat = table.concat;
local Insert = table.insert;
local LDExp = math.ldexp;
local GetFEnv = getfenv or function()
	return _ENV;
end;
local Setmetatable = setmetatable;
local PCall = pcall;
local Select = select;
local Unpack = unpack or table.unpack;
local ToNumber = tonumber;
local function VMCall(ByteString, vmenv, ...)
	local DIP = 1;
	local repeatNext;
	ByteString = Subg(Sub(ByteString, 5), "..", function(byte)
		if (Byte(byte, 2) == 81) then
			repeatNext = StrToNumber(Sub(byte, 1, 1));
			return "";
		else
			local a = Char(StrToNumber(byte, 16));
			if repeatNext then
				local b = Rep(a, repeatNext);
				repeatNext = nil;
				return b;
			else
				return a;
			end
		end
	end);
	local function gBit(Bit, Start, End)
		if End then
			local Res = (Bit / (2 ^ (Start - 1))) % (2 ^ (((End - 1) - (Start - 1)) + 1));
			return Res - (Res % 1);
		else
			local Plc = 2 ^ (Start - 1);
			return (((Bit % (Plc + Plc)) >= Plc) and 1) or 0;
		end
	end
	local function gBits8()
		local a = Byte(ByteString, DIP, DIP);
		DIP = DIP + 1;
		return a;
	end
	local function gBits16()
		local a, b = Byte(ByteString, DIP, DIP + 2);
		DIP = DIP + 2;
		return (b * 256) + a;
	end
	local function gBits32()
		local a, b, c, d = Byte(ByteString, DIP, DIP + 3);
		DIP = DIP + 4;
		return (d * 16777216) + (c * 65536) + (b * 256) + a;
	end
	local function gFloat()
		local Left = gBits32();
		local Right = gBits32();
		local IsNormal = 1;
		local Mantissa = (gBit(Right, 1, 20) * (2 ^ 32)) + Left;
		local Exponent = gBit(Right, 21, 31);
		local Sign = ((gBit(Right, 32) == 1) and -1) or 1;
		if (Exponent == 0) then
			if (Mantissa == 0) then
				return Sign * 0;
			else
				Exponent = 1;
				IsNormal = 0;
			end
		elseif (Exponent == 2047) then
			return ((Mantissa == 0) and (Sign * (1 / 0))) or (Sign * NaN);
		end
		return LDExp(Sign, Exponent - 1023) * (IsNormal + (Mantissa / (2 ^ 52)));
	end
	local function gString(Len)
		local Str;
		if not Len then
			Len = gBits32();
			if (Len == 0) then
				return "";
			end
		end
		Str = Sub(ByteString, DIP, (DIP + Len) - 1);
		DIP = DIP + Len;
		local FStr = {};
		for Idx = 1, #Str do
			FStr[Idx] = Char(Byte(Sub(Str, Idx, Idx)));
		end
		return Concat(FStr);
	end
	local gInt = gBits32;
	local function _R(...)
		return {...}, Select("#", ...);
	end
	local function Deserialize()
		local Instrs = {};
		local Functions = {};
		local Lines = {};
		local Chunk = {Instrs,Functions,nil,Lines};
		local ConstCount = gBits32();
		local Consts = {};
		for Idx = 1, ConstCount do
			local Type = gBits8();
			local Cons;
			if (Type == 1) then
				Cons = gBits8() ~= 0;
			elseif (Type == 2) then
				Cons = gFloat();
			elseif (Type == 3) then
				Cons = gString();
			end
			Consts[Idx] = Cons;
		end
		Chunk[3] = gBits8();
		for Idx = 1, gBits32() do
			local Descriptor = gBits8();
			if (gBit(Descriptor, 1, 1) == 0) then
				local Type = gBit(Descriptor, 2, 3);
				local Mask = gBit(Descriptor, 4, 6);
				local Inst = {gBits16(),gBits16(),nil,nil};
				if (Type == 0) then
					Inst[3] = gBits16();
					Inst[4] = gBits16();
				elseif (Type == 1) then
					Inst[3] = gBits32();
				elseif (Type == 2) then
					Inst[3] = gBits32() - (2 ^ 16);
				elseif (Type == 3) then
					Inst[3] = gBits32() - (2 ^ 16);
					Inst[4] = gBits16();
				end
				if (gBit(Mask, 1, 1) == 1) then
					Inst[2] = Consts[Inst[2]];
				end
				if (gBit(Mask, 2, 2) == 1) then
					Inst[3] = Consts[Inst[3]];
				end
				if (gBit(Mask, 3, 3) == 1) then
					Inst[4] = Consts[Inst[4]];
				end
				Instrs[Idx] = Inst;
			end
		end
		for Idx = 1, gBits32() do
			Functions[Idx - 1] = Deserialize();
		end
		return Chunk;
	end
	local function Wrap(Chunk, Upvalues, Env)
		local Instr = Chunk[1];
		local Proto = Chunk[2];
		local Params = Chunk[3];
		return function(...)
			local Instr = Instr;
			local Proto = Proto;
			local Params = Params;
			local _R = _R;
			local VIP = 1;
			local Top = -1;
			local Vararg = {};
			local Args = {...};
			local PCount = Select("#", ...) - 1;
			local Lupvals = {};
			local Stk = {};
			for Idx = 0, PCount do
				if (Idx >= Params) then
					Vararg[Idx - Params] = Args[Idx + 1];
				else
					Stk[Idx] = Args[Idx + 1];
				end
			end
			local Varargsz = (PCount - Params) + 1;
			local Inst;
			local Enum;
			while true do
				Inst = Instr[VIP];
				Enum = Inst[1];
				if (Enum <= 216) then
					if (Enum <= 107) then
						if (Enum <= 53) then
							if (Enum <= 26) then
								if (Enum <= 12) then
									if (Enum <= 5) then
										if (Enum <= 2) then
											if (Enum <= 0) then
												local Edx;
												local Results, Limit;
												local B;
												local A;
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Env[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												B = Stk[Inst[3]];
												Stk[A + 1] = B;
												Stk[A] = B[Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
												Top = (Limit + A) - 1;
												Edx = 0;
												for Idx = A, Top do
													Edx = Edx + 1;
													Stk[Idx] = Results[Edx];
												end
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Env[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												B = Stk[Inst[3]];
												Stk[A + 1] = B;
												Stk[A] = B[Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
												Top = (Limit + A) - 1;
												Edx = 0;
												for Idx = A, Top do
													Edx = Edx + 1;
													Stk[Idx] = Results[Edx];
												end
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Env[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												B = Stk[Inst[3]];
												Stk[A + 1] = B;
												Stk[A] = B[Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
												Top = (Limit + A) - 1;
												Edx = 0;
												for Idx = A, Top do
													Edx = Edx + 1;
													Stk[Idx] = Results[Edx];
												end
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Env[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												B = Stk[Inst[3]];
												Stk[A + 1] = B;
												Stk[A] = B[Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
												Top = (Limit + A) - 1;
												Edx = 0;
												for Idx = A, Top do
													Edx = Edx + 1;
													Stk[Idx] = Results[Edx];
												end
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Env[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												B = Stk[Inst[3]];
												Stk[A + 1] = B;
												Stk[A] = B[Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
												Top = (Limit + A) - 1;
												Edx = 0;
												for Idx = A, Top do
													Edx = Edx + 1;
													Stk[Idx] = Results[Edx];
												end
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Env[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												B = Stk[Inst[3]];
												Stk[A + 1] = B;
												Stk[A] = B[Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
												Top = (Limit + A) - 1;
												Edx = 0;
												for Idx = A, Top do
													Edx = Edx + 1;
													Stk[Idx] = Results[Edx];
												end
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Env[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												B = Stk[Inst[3]];
												Stk[A + 1] = B;
												Stk[A] = B[Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
												Top = (Limit + A) - 1;
												Edx = 0;
												for Idx = A, Top do
													Edx = Edx + 1;
													Stk[Idx] = Results[Edx];
												end
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Env[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												B = Stk[Inst[3]];
												Stk[A + 1] = B;
												Stk[A] = B[Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
											elseif (Enum == 1) then
												local B;
												local A;
												Stk[Inst[2]] = Env[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Upvalues[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Stk[A + 1]);
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Upvalues[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												B = Stk[Inst[3]];
												Stk[A + 1] = B;
												Stk[A] = B[Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Env[Inst[3]];
											else
												local A;
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												A = Inst[2];
												Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Stk[Inst[3]];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
												VIP = VIP + 1;
												Inst = Instr[VIP];
												Stk[Inst[2]] = Inst[3];
											end
										elseif (Enum <= 3) then
											local A;
											Stk[Inst[2]] = Env[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Stk[A + 1]);
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											if (Stk[Inst[2]] == Stk[Inst[4]]) then
												VIP = VIP + 1;
											else
												VIP = Inst[3];
											end
										elseif (Enum == 4) then
											local Edx;
											local Results;
											local A;
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results = {Stk[A](Unpack(Stk, A + 1, Inst[3]))};
											Edx = 0;
											for Idx = A, Inst[4] do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											if Stk[Inst[2]] then
												VIP = VIP + 1;
											else
												VIP = Inst[3];
											end
										else
											local A;
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Env[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]] - Inst[4];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
										end
									elseif (Enum <= 8) then
										if (Enum <= 6) then
											local A;
											Stk[Inst[2]] = {};
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										elseif (Enum == 7) then
											local B;
											local A;
											A = Inst[2];
											Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											B = Stk[Inst[3]];
											Stk[A + 1] = B;
											Stk[A] = B[Stk[Inst[4]]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
										else
											local Edx;
											local Results, Limit;
											local A;
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
											Top = (Limit + A) - 1;
											Edx = 0;
											for Idx = A, Top do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											if not Stk[Inst[2]] then
												VIP = VIP + 1;
											else
												VIP = Inst[3];
											end
										end
									elseif (Enum <= 10) then
										if (Enum > 9) then
											local B;
											local Edx;
											local Results, Limit;
											local A;
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
											Top = (Limit + A) - 1;
											Edx = 0;
											for Idx = A, Top do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											B = Stk[Inst[3]];
											Stk[A + 1] = B;
											Stk[A] = B[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
											Top = (Limit + A) - 1;
											Edx = 0;
											for Idx = A, Top do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											if Stk[Inst[2]] then
												VIP = VIP + 1;
											else
												VIP = Inst[3];
											end
										else
											Stk[Inst[2]] = Env[Inst[3]];
										end
									elseif (Enum == 11) then
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									else
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Stk[A + 1]);
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if (Stk[Inst[2]] == Stk[Inst[4]]) then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									end
								elseif (Enum <= 19) then
									if (Enum <= 15) then
										if (Enum <= 13) then
											local A;
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A](Stk[A + 1]);
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											if Stk[Inst[2]] then
												VIP = VIP + 1;
											else
												VIP = Inst[3];
											end
										elseif (Enum > 14) then
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											VIP = Inst[3];
										else
											local A;
											Stk[Inst[2]] = Env[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Env[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Inst[3]] = Inst[4];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											VIP = Inst[3];
										end
									elseif (Enum <= 17) then
										if (Enum > 16) then
											local A;
											Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Env[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
										else
											local A;
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3] ~= 0;
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3] ~= 0;
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3] ~= 0;
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3] ~= 0;
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3] ~= 0;
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3] ~= 0;
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3] ~= 0;
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3] ~= 0;
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3] ~= 0;
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
										end
									elseif (Enum > 18) then
										local Edx;
										local Results, Limit;
										local B;
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										B = Stk[Inst[4]];
										if B then
											VIP = VIP + 1;
										else
											Stk[Inst[2]] = B;
											VIP = Inst[3];
										end
									else
										Stk[Inst[2]] = {};
									end
								elseif (Enum <= 22) then
									if (Enum <= 20) then
										local B;
										local A;
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									elseif (Enum == 21) then
										local Results;
										local Edx;
										local Results, Limit;
										local B;
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Stk[A + 1]));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results = {Stk[A](Unpack(Stk, A + 1, Top))};
										Edx = 0;
										for Idx = A, Inst[4] do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										VIP = Inst[3];
									else
										local A;
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									end
								elseif (Enum <= 24) then
									if (Enum == 23) then
										local B;
										local A;
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
									else
										local B;
										local T;
										local A;
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A]();
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = {};
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										T = Stk[A];
										B = Inst[3];
										for Idx = 1, B do
											T[Idx] = Stk[A + Idx];
										end
									end
								elseif (Enum == 25) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								else
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] <= Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum <= 39) then
								if (Enum <= 32) then
									if (Enum <= 29) then
										if (Enum <= 27) then
											local B;
											local A;
											A = Inst[2];
											Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											B = Stk[Inst[3]];
											Stk[A + 1] = B;
											Stk[A] = B[Stk[Inst[4]]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = {};
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
										elseif (Enum > 28) then
											local A;
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A]();
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											if Stk[Inst[2]] then
												VIP = VIP + 1;
											else
												VIP = Inst[3];
											end
										else
											local B;
											local A;
											A = Inst[2];
											B = Stk[Inst[3]];
											Stk[A + 1] = B;
											Stk[A] = B[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Env[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											if Stk[Inst[2]] then
												VIP = VIP + 1;
											else
												VIP = Inst[3];
											end
										end
									elseif (Enum <= 30) then
										local A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
									elseif (Enum > 31) then
										local B;
										local A;
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									else
										local A;
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3] ~= 0;
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
									end
								elseif (Enum <= 35) then
									if (Enum <= 33) then
										local B;
										local A;
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Stk[A + 1]);
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] / Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] / Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
									elseif (Enum == 34) then
										local B;
										local A;
										Stk[Inst[2]][Inst[3]] = Inst[4];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if Stk[Inst[2]] then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									else
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									end
								elseif (Enum <= 37) then
									if (Enum > 36) then
										Stk[Inst[2]] = Stk[Inst[3]] - Inst[4];
									else
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Stk[A + 1]);
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if (Stk[Inst[2]] == Stk[Inst[4]]) then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									end
								elseif (Enum > 38) then
									local B;
									local A;
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local A;
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								end
							elseif (Enum <= 46) then
								if (Enum <= 42) then
									if (Enum <= 40) then
										local Edx;
										local Results, Limit;
										local B;
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										B = Stk[Inst[4]];
										if B then
											VIP = VIP + 1;
										else
											Stk[Inst[2]] = B;
											VIP = Inst[3];
										end
									elseif (Enum > 41) then
										local A;
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Stk[A + 1]);
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if (Stk[Inst[2]] ~= Stk[Inst[4]]) then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									else
										local A;
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										do
											return Stk[Inst[2]];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										do
											return;
										end
									end
								elseif (Enum <= 44) then
									if (Enum == 43) then
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									elseif (Stk[Inst[2]] <= Inst[4]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Enum > 45) then
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								else
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] == Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum <= 49) then
								if (Enum <= 47) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								elseif (Enum == 48) then
									local B = Stk[Inst[4]];
									if B then
										VIP = VIP + 1;
									else
										Stk[Inst[2]] = B;
										VIP = Inst[3];
									end
								else
									local A;
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								end
							elseif (Enum <= 51) then
								if (Enum > 50) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] ~= Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								end
							elseif (Enum > 52) then
								local A;
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] / Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] / Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							end
						elseif (Enum <= 80) then
							if (Enum <= 66) then
								if (Enum <= 59) then
									if (Enum <= 56) then
										if (Enum <= 54) then
											local Edx;
											local Results, Limit;
											local A;
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
											Top = (Limit + A) - 1;
											Edx = 0;
											for Idx = A, Top do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
											Top = (Limit + A) - 1;
											Edx = 0;
											for Idx = A, Top do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
											Top = (Limit + A) - 1;
											Edx = 0;
											for Idx = A, Top do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
											Top = (Limit + A) - 1;
											Edx = 0;
											for Idx = A, Top do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
											Top = (Limit + A) - 1;
											Edx = 0;
											for Idx = A, Top do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
											Top = (Limit + A) - 1;
											Edx = 0;
											for Idx = A, Top do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
											Top = (Limit + A) - 1;
											Edx = 0;
											for Idx = A, Top do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
										elseif (Enum > 55) then
											local Edx;
											local Results, Limit;
											local A;
											Stk[Inst[2]] = Upvalues[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
											Top = (Limit + A) - 1;
											Edx = 0;
											for Idx = A, Top do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											if not Stk[Inst[2]] then
												VIP = VIP + 1;
											else
												VIP = Inst[3];
											end
										else
											local Edx;
											local Results, Limit;
											local A;
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
											Top = (Limit + A) - 1;
											Edx = 0;
											for Idx = A, Top do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											if Stk[Inst[2]] then
												VIP = VIP + 1;
											else
												VIP = Inst[3];
											end
										end
									elseif (Enum <= 57) then
										local B;
										local A;
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									elseif (Enum == 58) then
										local Edx;
										local Results, Limit;
										local B;
										local A;
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if Stk[Inst[2]] then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									else
										local Edx;
										local Results;
										local B;
										local A;
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] / Inst[4];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results = {Stk[A](Unpack(Stk, A + 1, Inst[3]))};
										Edx = 0;
										for Idx = A, Inst[4] do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if Stk[Inst[2]] then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									end
								elseif (Enum <= 62) then
									if (Enum <= 60) then
										local A = Inst[2];
										do
											return Stk[A](Unpack(Stk, A + 1, Inst[3]));
										end
									elseif (Enum == 61) then
										local NewProto = Proto[Inst[3]];
										local NewUvals;
										local Indexes = {};
										NewUvals = Setmetatable({}, {__index=function(_, Key)
											local Val = Indexes[Key];
											return Val[1][Val[2]];
										end,__newindex=function(_, Key, Value)
											local Val = Indexes[Key];
											Val[1][Val[2]] = Value;
										end});
										for Idx = 1, Inst[4] do
											VIP = VIP + 1;
											local Mvm = Instr[VIP];
											if (Mvm[1] == 111) then
												Indexes[Idx - 1] = {Stk,Mvm[3]};
											else
												Indexes[Idx - 1] = {Upvalues,Mvm[3]};
											end
											Lupvals[#Lupvals + 1] = Indexes;
										end
										Stk[Inst[2]] = Wrap(NewProto, NewUvals, Env);
									else
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									end
								elseif (Enum <= 64) then
									if (Enum > 63) then
										local A;
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] / Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if Stk[Inst[2]] then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									else
										local A;
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
									end
								elseif (Enum > 65) then
									for Idx = Inst[2], Inst[3] do
										Stk[Idx] = nil;
									end
								else
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum <= 73) then
								if (Enum <= 69) then
									if (Enum <= 67) then
										do
											return Stk[Inst[2]];
										end
									elseif (Enum > 68) then
										local A;
										Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									else
										local B;
										local A;
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if Stk[Inst[2]] then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									end
								elseif (Enum <= 71) then
									if (Enum > 70) then
										local B;
										local A;
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
									else
										local B;
										local A;
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if not Stk[Inst[2]] then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									end
								elseif (Enum > 72) then
									local A = Inst[2];
									local Results, Limit = _R(Stk[A]());
									Top = (Limit + A) - 1;
									local Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
								else
									local A;
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								end
							elseif (Enum <= 76) then
								if (Enum <= 74) then
									Upvalues[Inst[3]] = Stk[Inst[2]];
								elseif (Enum == 75) then
									local B;
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] / Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] - Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									VIP = Inst[3];
								else
									local A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
								end
							elseif (Enum <= 78) then
								if (Enum > 77) then
									local B;
									local T;
									local A;
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									T = Stk[A];
									B = Inst[3];
									for Idx = 1, B do
										T[Idx] = Stk[A + Idx];
									end
								else
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum > 79) then
								local A;
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							else
								local A;
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							end
						elseif (Enum <= 93) then
							if (Enum <= 86) then
								if (Enum <= 83) then
									if (Enum <= 81) then
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									elseif (Enum > 82) then
										local A = Inst[2];
										local C = Inst[4];
										local CB = A + 2;
										local Result = {Stk[A](Stk[A + 1], Stk[CB])};
										for Idx = 1, C do
											Stk[CB + Idx] = Result[Idx];
										end
										local R = Result[1];
										if R then
											Stk[CB] = R;
											VIP = Inst[3];
										else
											VIP = VIP + 1;
										end
									else
										local A = Inst[2];
										local T = Stk[A];
										local B = Inst[3];
										for Idx = 1, B do
											T[Idx] = Stk[A + Idx];
										end
									end
								elseif (Enum <= 84) then
									Stk[Inst[2]][Inst[3]] = Inst[4];
								elseif (Enum == 85) then
									local K;
									local B;
									local A;
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									B = Inst[3];
									K = Stk[B];
									for Idx = B + 1, Inst[4] do
										K = K .. Stk[Idx];
									end
									Stk[Inst[2]] = K;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								end
							elseif (Enum <= 89) then
								if (Enum <= 87) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] / Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] - Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									VIP = Inst[3];
								elseif (Enum > 88) then
									local A;
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] == Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local A;
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = -Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] - Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
								end
							elseif (Enum <= 91) then
								if (Enum > 90) then
									local A;
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] - Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								else
									local Edx;
									local Results;
									local A;
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results = {Stk[A](Stk[A + 1])};
									Edx = 0;
									for Idx = A, Inst[4] do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									VIP = Inst[3];
								end
							elseif (Enum > 92) then
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							else
								local B;
								local A;
								Stk[Inst[2]] = Inst[3] ~= 0;
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							end
						elseif (Enum <= 100) then
							if (Enum <= 96) then
								if (Enum <= 94) then
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
								elseif (Enum == 95) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] > Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = VIP + Inst[3];
									end
								else
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] == Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum <= 98) then
								if (Enum == 97) then
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local Offset;
									local T;
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = {};
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									T = Stk[A];
									Offset = (Inst[4] - 1) * 50;
									for Idx = A + 1, Top do
										T[(Offset + Idx) - A] = Stk[Idx];
									end
								end
							elseif (Enum == 99) then
								local A = Inst[2];
								do
									return Unpack(Stk, A, A + Inst[3]);
								end
							else
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							end
						elseif (Enum <= 103) then
							if (Enum <= 101) then
								local B;
								local A;
								Stk[Inst[2]] = Inst[3] ~= 0;
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							elseif (Enum > 102) then
								local A;
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
							else
								local A;
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Stk[A + 1]);
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] ~= Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							end
						elseif (Enum <= 105) then
							if (Enum > 104) then
								local B;
								local A;
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							end
						elseif (Enum > 106) then
							local A;
							Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3] ~= 0;
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
						else
							local Edx;
							local Results, Limit;
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
						end
					elseif (Enum <= 161) then
						if (Enum <= 134) then
							if (Enum <= 120) then
								if (Enum <= 113) then
									if (Enum <= 110) then
										if (Enum <= 108) then
											local A = Inst[2];
											local Results = {Stk[A](Unpack(Stk, A + 1, Inst[3]))};
											local Edx = 0;
											for Idx = A, Inst[4] do
												Edx = Edx + 1;
												Stk[Idx] = Results[Edx];
											end
										elseif (Enum == 109) then
											Stk[Inst[2]] = Inst[3] ~= 0;
											VIP = VIP + 1;
										else
											Stk[Inst[2]] = Stk[Inst[3]] / Inst[4];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]] / Inst[4];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											VIP = Inst[3];
										end
									elseif (Enum <= 111) then
										Stk[Inst[2]] = Stk[Inst[3]];
									elseif (Enum > 112) then
										local A = Inst[2];
										do
											return Stk[A], Stk[A + 1];
										end
									else
										local A;
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
									end
								elseif (Enum <= 116) then
									if (Enum <= 114) then
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Upvalues[Inst[3]] = Stk[Inst[2]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Stk[A + 1]);
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
									elseif (Enum == 115) then
										local B;
										local A;
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
									else
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if Stk[Inst[2]] then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									end
								elseif (Enum <= 118) then
									if (Enum == 117) then
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Stk[A + 1]));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										do
											return Stk[A](Unpack(Stk, A + 1, Top));
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										do
											return Unpack(Stk, A, Top);
										end
									else
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if Stk[Inst[2]] then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									end
								elseif (Enum == 119) then
									local A;
									Stk[Inst[2]][Inst[3]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								else
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]]();
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
								end
							elseif (Enum <= 127) then
								if (Enum <= 123) then
									if (Enum <= 121) then
										local B;
										local T;
										local A;
										Stk[Inst[2]] = {};
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										T = Stk[A];
										B = Inst[3];
										for Idx = 1, B do
											T[Idx] = Stk[A + Idx];
										end
									elseif (Enum > 122) then
										local Edx;
										local Results, Limit;
										local B;
										local A;
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										do
											return Stk[A](Unpack(Stk, A + 1, Top));
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										do
											return Unpack(Stk, A, Top);
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										do
											return;
										end
									else
										local B;
										local A;
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
									end
								elseif (Enum <= 125) then
									if (Enum > 124) then
										local B;
										local Edx;
										local Results, Limit;
										local A;
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
									else
										local B;
										local A;
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
									end
								elseif (Enum > 126) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] == Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								end
							elseif (Enum <= 130) then
								if (Enum <= 128) then
									local Edx;
									local Results;
									local A;
									A = Inst[2];
									Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]]();
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results = {Stk[A](Stk[A + 1])};
									Edx = 0;
									for Idx = A, Inst[4] do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									VIP = Inst[3];
								elseif (Enum == 129) then
									local A;
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								else
									local A;
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
								end
							elseif (Enum <= 132) then
								if (Enum == 131) then
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] == Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								end
							elseif (Enum == 133) then
								Stk[Inst[2]] = Inst[3] ~= 0;
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Upvalues[Inst[3]] = Stk[Inst[2]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								for Idx = Inst[2], Inst[3] do
									Stk[Idx] = nil;
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Upvalues[Inst[3]] = Stk[Inst[2]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								for Idx = Inst[2], Inst[3] do
									Stk[Idx] = nil;
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Upvalues[Inst[3]] = Stk[Inst[2]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								for Idx = Inst[2], Inst[3] do
									Stk[Idx] = nil;
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Upvalues[Inst[3]] = Stk[Inst[2]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]]();
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
							else
								local A;
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Stk[A + 1]);
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							end
						elseif (Enum <= 147) then
							if (Enum <= 140) then
								if (Enum <= 137) then
									if (Enum <= 135) then
										local Edx;
										local Results, Limit;
										local B;
										local A;
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										do
											return;
										end
									elseif (Enum > 136) then
										local B;
										local A;
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = {};
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3] ~= 0;
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									else
										local B;
										local A;
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									end
								elseif (Enum <= 138) then
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Upvalues[Inst[3]] = Stk[Inst[2]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									do
										return;
									end
								elseif (Enum > 139) then
									Stk[Inst[2]] = -Stk[Inst[3]];
								else
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								end
							elseif (Enum <= 143) then
								if (Enum <= 141) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] - Inst[4];
								elseif (Enum == 142) then
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = {};
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
								else
									local Offset;
									local T;
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = {};
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									T = Stk[A];
									Offset = (Inst[4] - 1) * 50;
									for Idx = A + 1, Top do
										T[(Offset + Idx) - A] = Stk[Idx];
									end
								end
							elseif (Enum <= 145) then
								if (Enum > 144) then
									local B;
									local A;
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								else
									local B;
									local A;
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								end
							elseif (Enum == 146) then
								local A;
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] < Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							end
						elseif (Enum <= 154) then
							if (Enum <= 150) then
								if (Enum <= 148) then
									local B;
									local A;
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									do
										return Stk[A](Unpack(Stk, A + 1, Inst[3]));
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									do
										return Unpack(Stk, A, Top);
									end
								elseif (Enum == 149) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A]();
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] % Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
								elseif (Stk[Inst[2]] < Inst[4]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Enum <= 152) then
								if (Enum > 151) then
									local A;
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								else
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] / Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									do
										return Unpack(Stk, A, A + Inst[3]);
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									do
										return;
									end
								end
							elseif (Enum > 153) then
								local A;
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = -Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = -Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Stk[A + 1]);
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							else
								local A;
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							end
						elseif (Enum <= 157) then
							if (Enum <= 155) then
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							elseif (Enum > 156) then
								local A;
								Stk[Inst[2]] = {};
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							else
								local Edx;
								local Results, Limit;
								local B;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Top));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								VIP = Inst[3];
							end
						elseif (Enum <= 159) then
							if (Enum == 158) then
								local A;
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							elseif (Stk[Inst[2]] == Stk[Inst[4]]) then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						elseif (Enum > 160) then
							local A;
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A](Unpack(Stk, A + 1, Inst[3]));
						else
							local B;
							local A;
							A = Inst[2];
							B = Stk[Inst[3]];
							Stk[A + 1] = B;
							Stk[A] = B[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if not Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum <= 188) then
						if (Enum <= 174) then
							if (Enum <= 167) then
								if (Enum <= 164) then
									if (Enum <= 162) then
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
									elseif (Enum > 163) then
										local A;
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Stk[A + 1]);
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if (Stk[Inst[2]] == Stk[Inst[4]]) then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									else
										local Edx;
										local Results, Limit;
										local B;
										local A;
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
									end
								elseif (Enum <= 165) then
									local A;
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								elseif (Enum == 166) then
									local A;
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] == Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local A;
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
								end
							elseif (Enum <= 170) then
								if (Enum <= 168) then
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								elseif (Enum > 169) then
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									do
										return Stk[Inst[2]];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									do
										return;
									end
								else
									local A = Inst[2];
									local B = Inst[3];
									for Idx = A, B do
										Stk[Idx] = Vararg[Idx - A];
									end
								end
							elseif (Enum <= 172) then
								if (Enum == 171) then
									local Edx;
									local Results, Limit;
									local B;
									local A;
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								else
									local A;
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
								end
							elseif (Enum == 173) then
								local A;
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							else
								local A;
								Stk[Inst[2]] = {};
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
							end
						elseif (Enum <= 181) then
							if (Enum <= 177) then
								if (Enum <= 175) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									for Idx = Inst[2], Inst[3] do
										Stk[Idx] = nil;
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Enum == 176) then
									local A;
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A]();
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Inst[2] < Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if not Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum <= 179) then
								if (Enum > 178) then
									local A = Inst[2];
									local Results = {Stk[A]()};
									local Limit = Inst[4];
									local Edx = 0;
									for Idx = A, Limit do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
								else
									local A;
									Stk[Inst[2]] = Inst[3] - Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								end
							elseif (Enum == 180) then
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Upvalues[Inst[3]] = Stk[Inst[2]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Stk[A + 1]);
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							end
						elseif (Enum <= 184) then
							if (Enum <= 182) then
								local Edx;
								local Results, Limit;
								local B;
								local A;
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Enum == 183) then
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								local A;
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							end
						elseif (Enum <= 186) then
							if (Enum > 185) then
								local A;
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = {};
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							else
								local A;
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = #Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							end
						elseif (Enum > 187) then
							local A;
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] - Inst[4];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] - Inst[4];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
						else
							local Edx;
							local Results, Limit;
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if (Stk[Inst[2]] == Inst[4]) then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum <= 202) then
						if (Enum <= 195) then
							if (Enum <= 191) then
								if (Enum <= 189) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
								elseif (Enum > 190) then
									if (Inst[2] < Stk[Inst[4]]) then
										VIP = Inst[3];
									else
										VIP = VIP + 1;
									end
								else
									local A;
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
								end
							elseif (Enum <= 193) then
								if (Enum > 192) then
									local A;
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] ~= Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Stk[Inst[2]] <= Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Enum == 194) then
								Stk[Inst[2]] = Stk[Inst[3]] % Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] % Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							else
								Stk[Inst[2]]();
							end
						elseif (Enum <= 198) then
							if (Enum <= 196) then
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							elseif (Enum > 197) then
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								do
									return;
								end
							else
								local A = Inst[2];
								local Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Top)));
								Top = (Limit + A) - 1;
								local Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
							end
						elseif (Enum <= 200) then
							if (Enum == 199) then
								Stk[Inst[2]] = Upvalues[Inst[3]];
							else
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							end
						elseif (Enum == 201) then
							local A;
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
						else
							local Edx;
							local Results, Limit;
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum <= 209) then
						if (Enum <= 205) then
							if (Enum <= 203) then
								if (Stk[Inst[2]] ~= Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Enum > 204) then
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Inst[4]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								local A;
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
							end
						elseif (Enum <= 207) then
							if (Enum == 206) then
								local A;
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Stk[A + 1]);
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Stk[A + 1]);
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] <= Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							end
						elseif (Enum > 208) then
							local B;
							local A;
							A = Inst[2];
							Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							B = Stk[Inst[3]];
							Stk[A + 1] = B;
							Stk[A] = B[Stk[Inst[4]]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
						else
							local B;
							local Edx;
							local Results, Limit;
							local A;
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A](Unpack(Stk, A + 1, Top));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							B = Stk[Inst[3]];
							Stk[A + 1] = B;
							Stk[A] = B[Stk[Inst[4]]];
						end
					elseif (Enum <= 212) then
						if (Enum <= 210) then
							Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
						elseif (Enum == 211) then
							local A;
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A]();
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = {};
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = {};
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = {};
							VIP = VIP + 1;
							Inst = Instr[VIP];
							for Idx = Inst[2], Inst[3] do
								Stk[Idx] = nil;
							end
						else
							local A = Inst[2];
							Stk[A](Stk[A + 1]);
						end
					elseif (Enum <= 214) then
						if (Enum == 213) then
							local B;
							local A;
							A = Inst[2];
							Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							B = Stk[Inst[3]];
							Stk[A + 1] = B;
							Stk[A] = B[Stk[Inst[4]]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
						else
							local A;
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Stk[A + 1]);
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if not Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum > 215) then
						local A;
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
					else
						local A;
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					end
				elseif (Enum <= 325) then
					if (Enum <= 270) then
						if (Enum <= 243) then
							if (Enum <= 229) then
								if (Enum <= 222) then
									if (Enum <= 219) then
										if (Enum <= 217) then
											local A;
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
										elseif (Enum == 218) then
											local B = Stk[Inst[4]];
											if not B then
												VIP = VIP + 1;
											else
												Stk[Inst[2]] = B;
												VIP = Inst[3];
											end
										else
											local B;
											local A;
											A = Inst[2];
											Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											B = Stk[Inst[3]];
											Stk[A + 1] = B;
											Stk[A] = B[Stk[Inst[4]]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											A = Inst[2];
											Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Stk[Inst[3]];
											VIP = VIP + 1;
											Inst = Instr[VIP];
											Stk[Inst[2]] = Inst[3];
										end
									elseif (Enum <= 220) then
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									elseif (Enum > 221) then
										local A;
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if (Stk[Inst[2]] < Stk[Inst[4]]) then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									else
										Stk[Inst[2]] = Stk[Inst[3]] % Inst[4];
									end
								elseif (Enum <= 225) then
									if (Enum <= 223) then
										local A;
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										do
											return Stk[A](Unpack(Stk, A + 1, Inst[3]));
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										do
											return Unpack(Stk, A, Top);
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										do
											return;
										end
									elseif (Enum == 224) then
										Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									else
										local A;
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										do
											return Stk[A](Unpack(Stk, A + 1, Inst[3]));
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										do
											return Unpack(Stk, A, Top);
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										VIP = Inst[3];
									end
								elseif (Enum <= 227) then
									if (Enum == 226) then
										local A;
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if Stk[Inst[2]] then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									else
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3] ~= 0;
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									end
								elseif (Enum > 228) then
									local VA;
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Top = (A + Varargsz) - 1;
									for Idx = A, Top do
										VA = Vararg[Idx - A];
										Stk[Idx] = VA;
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									do
										return Stk[A](Unpack(Stk, A + 1, Top));
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									do
										return Unpack(Stk, A, Top);
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									do
										return;
									end
								else
									local A = Inst[2];
									Stk[A] = Stk[A]();
								end
							elseif (Enum <= 236) then
								if (Enum <= 232) then
									if (Enum <= 230) then
										local A;
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3] ~= 0;
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									elseif (Enum == 231) then
										local A;
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Stk[A + 1]);
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if not Stk[Inst[2]] then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									else
										local A = Inst[2];
										local B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Inst[4]];
									end
								elseif (Enum <= 234) then
									if (Enum == 233) then
										local A;
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A](Stk[A + 1]);
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A](Stk[A + 1]);
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if Stk[Inst[2]] then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									else
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									end
								elseif (Enum > 235) then
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
								else
									local Offset;
									local T;
									local Edx;
									local Results, Limit;
									local A;
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									T = Stk[A];
									Offset = (Inst[4] - 1) * 50;
									for Idx = A + 1, Top do
										T[(Offset + Idx) - A] = Stk[Idx];
									end
								end
							elseif (Enum <= 239) then
								if (Enum <= 237) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] == Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Enum == 238) then
									local B;
									local A;
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
								elseif not Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Enum <= 241) then
								if (Enum > 240) then
									local A = Inst[2];
									local T = Stk[A];
									local Offset = (Inst[4] - 1) * 50;
									for Idx = A + 1, Top do
										T[(Offset + Idx) - A] = Stk[Idx];
									end
								else
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								end
							elseif (Enum > 242) then
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							else
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							end
						elseif (Enum <= 256) then
							if (Enum <= 249) then
								if (Enum <= 246) then
									if (Enum <= 244) then
										local B;
										local A;
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										B = Stk[Inst[3]];
										Stk[A + 1] = B;
										Stk[A] = B[Stk[Inst[4]]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									elseif (Enum > 245) then
										local A;
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
									else
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Env[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Stk[A + 1]));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									end
								elseif (Enum <= 247) then
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								elseif (Enum == 248) then
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = {};
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
								else
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								end
							elseif (Enum <= 252) then
								if (Enum <= 250) then
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Enum > 251) then
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								else
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								end
							elseif (Enum <= 254) then
								if (Enum == 253) then
									local B;
									local A;
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								else
									local A;
									Upvalues[Inst[3]] = Stk[Inst[2]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] == Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum > 255) then
								Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
							else
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							end
						elseif (Enum <= 263) then
							if (Enum <= 259) then
								if (Enum <= 257) then
									local Edx;
									local Results, Limit;
									local B;
									local A;
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								elseif (Enum > 258) then
									local A;
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A]();
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								else
									local B;
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum <= 261) then
								if (Enum > 260) then
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
								end
							elseif (Enum > 262) then
								local Edx;
								local Results, Limit;
								local B;
								local A;
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							else
								local Edx;
								local Results, Limit;
								local B;
								local A;
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								B = Stk[Inst[4]];
								if B then
									VIP = VIP + 1;
								else
									Stk[Inst[2]] = B;
									VIP = Inst[3];
								end
							end
						elseif (Enum <= 266) then
							if (Enum <= 264) then
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							elseif (Enum > 265) then
								local A;
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
							else
								local A;
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Stk[A + 1]);
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							end
						elseif (Enum <= 268) then
							if (Enum == 267) then
								local B;
								local A;
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								local Edx;
								local Results, Limit;
								local B;
								local A;
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							end
						elseif (Enum == 269) then
							local A;
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if (Stk[Inst[2]] == Stk[Inst[4]]) then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						else
							local Step;
							local Index;
							local A;
							Stk[Inst[2]] = {};
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = #Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Index = Stk[A];
							Step = Stk[A + 2];
							if (Step > 0) then
								if (Index > Stk[A + 1]) then
									VIP = Inst[3];
								else
									Stk[A + 3] = Index;
								end
							elseif (Index < Stk[A + 1]) then
								VIP = Inst[3];
							else
								Stk[A + 3] = Index;
							end
						end
					elseif (Enum <= 297) then
						if (Enum <= 283) then
							if (Enum <= 276) then
								if (Enum <= 273) then
									if (Enum <= 271) then
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if (Stk[Inst[2]] < Stk[Inst[4]]) then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									elseif (Enum > 272) then
										local A;
										Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									else
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
									end
								elseif (Enum <= 274) then
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								elseif (Enum > 275) then
									local Offset;
									local T;
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									T = Stk[A];
									Offset = (Inst[4] - 1) * 50;
									for Idx = A + 1, Top do
										T[(Offset + Idx) - A] = Stk[Idx];
									end
								elseif (Stk[Inst[2]] == Inst[4]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Enum <= 279) then
								if (Enum <= 277) then
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if not Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Enum == 278) then
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if not Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Stk[Inst[2]] > Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = VIP + Inst[3];
								end
							elseif (Enum <= 281) then
								if (Enum == 280) then
									if (Inst[2] > Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
								end
							elseif (Enum > 282) then
								do
									return;
								end
							else
								local Edx;
								local Results;
								local A;
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results = {Stk[A](Unpack(Stk, A + 1, Inst[3]))};
								Edx = 0;
								for Idx = A, Inst[4] do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							end
						elseif (Enum <= 290) then
							if (Enum <= 286) then
								if (Enum <= 284) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] ~= Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Enum == 285) then
									local B;
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									do
										return;
									end
								else
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] ~= Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum <= 288) then
								if (Enum == 287) then
									local B;
									local A;
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								else
									local A;
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] == Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum > 289) then
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							else
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								for Idx = Inst[2], Inst[3] do
									Stk[Idx] = nil;
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
							end
						elseif (Enum <= 293) then
							if (Enum <= 291) then
								local A;
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							elseif (Enum == 292) then
								local A;
								Stk[Inst[2]][Inst[3]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							else
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							end
						elseif (Enum <= 295) then
							if (Enum > 294) then
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = {};
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
							else
								local Edx;
								local Results, Limit;
								local B;
								local A;
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								B = Stk[Inst[4]];
								if B then
									VIP = VIP + 1;
								else
									Stk[Inst[2]] = B;
									VIP = Inst[3];
								end
							end
						elseif (Enum > 296) then
							local A;
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A](Stk[A + 1]);
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						else
							local Edx;
							local Results, Limit;
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum <= 311) then
						if (Enum <= 304) then
							if (Enum <= 300) then
								if (Enum <= 298) then
									local B;
									local A;
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if not Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Enum > 299) then
									local B;
									local A;
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								else
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum <= 302) then
								if (Enum > 301) then
									local A;
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								end
							elseif (Enum > 303) then
								local A;
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								VIP = Inst[3];
							else
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							end
						elseif (Enum <= 307) then
							if (Enum <= 305) then
								local A = Inst[2];
								local T = Stk[A];
								local Offset = (Inst[4] - 1) * 50;
								for Idx = A + 1, Inst[3] do
									T[(Offset + Idx) - A] = Stk[Idx];
								end
							elseif (Enum > 306) then
								local B;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
							else
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							end
						elseif (Enum <= 309) then
							if (Enum == 308) then
								local A = Inst[2];
								local Results = {Stk[A](Unpack(Stk, A + 1, Top))};
								local Edx = 0;
								for Idx = A, Inst[4] do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
							else
								local A;
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								VIP = Inst[3];
							end
						elseif (Enum == 310) then
							Stk[Inst[2]] = Inst[3] - Stk[Inst[4]];
						else
							local Edx;
							local Results, Limit;
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum <= 318) then
						if (Enum <= 314) then
							if (Enum <= 312) then
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Enum == 313) then
								Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
							else
								local A;
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Stk[A + 1]);
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] / Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							end
						elseif (Enum <= 316) then
							if (Enum > 315) then
								local A = Inst[2];
								local Index = Stk[A];
								local Step = Stk[A + 2];
								if (Step > 0) then
									if (Index > Stk[A + 1]) then
										VIP = Inst[3];
									else
										Stk[A + 3] = Index;
									end
								elseif (Index < Stk[A + 1]) then
									VIP = Inst[3];
								else
									Stk[A + 3] = Index;
								end
							else
								local A;
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
							end
						elseif (Enum == 317) then
							Stk[Inst[2]] = Inst[3];
						else
							local Edx;
							local Results, Limit;
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Stk[A + 1]));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							do
								return Stk[A](Unpack(Stk, A + 1, Top));
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							do
								return Unpack(Stk, A, Top);
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							VIP = Inst[3];
						end
					elseif (Enum <= 321) then
						if (Enum <= 319) then
							local A;
							Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
						elseif (Enum == 320) then
							local Edx;
							local Results, Limit;
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if not Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						else
							local A;
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Stk[A + 1]);
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if (Stk[Inst[2]] == Stk[Inst[4]]) then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum <= 323) then
						if (Enum > 322) then
							local Offset;
							local T;
							local Edx;
							local Results, Limit;
							local A;
							Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = {};
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							T = Stk[A];
							Offset = (Inst[4] - 1) * 50;
							for Idx = A + 1, Top do
								T[(Offset + Idx) - A] = Stk[Idx];
							end
						else
							local B;
							local A;
							A = Inst[2];
							Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							B = Stk[Inst[3]];
							Stk[A + 1] = B;
							Stk[A] = B[Stk[Inst[4]]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
						end
					elseif (Enum > 324) then
						local Edx;
						local Results, Limit;
						local B;
						local A;
						Stk[Inst[2]] = Env[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						B = Stk[Inst[3]];
						Stk[A + 1] = B;
						Stk[A] = B[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Upvalues[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
						Top = (Limit + A) - 1;
						Edx = 0;
						for Idx = A, Top do
							Edx = Edx + 1;
							Stk[Idx] = Results[Edx];
						end
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						do
							return Stk[A](Unpack(Stk, A + 1, Top));
						end
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						do
							return Unpack(Stk, A, Top);
						end
						VIP = VIP + 1;
						Inst = Instr[VIP];
						do
							return;
						end
					else
						Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
					end
				elseif (Enum <= 379) then
					if (Enum <= 352) then
						if (Enum <= 338) then
							if (Enum <= 331) then
								if (Enum <= 328) then
									if (Enum <= 326) then
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										if Stk[Inst[2]] then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									elseif (Enum == 327) then
										local A = Inst[2];
										do
											return Stk[A](Unpack(Stk, A + 1, Top));
										end
									else
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
										Top = (Limit + A) - 1;
										Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									end
								elseif (Enum <= 329) then
									local A;
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
								elseif (Enum > 330) then
									Stk[Inst[2]] = Stk[Inst[3]] % Stk[Inst[4]];
								else
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									for Idx = Inst[2], Inst[3] do
										Stk[Idx] = nil;
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if not Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum <= 334) then
								if (Enum <= 332) then
									local B;
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									B = Stk[Inst[4]];
									if B then
										VIP = VIP + 1;
									else
										Stk[Inst[2]] = B;
										VIP = Inst[3];
									end
								elseif (Enum > 333) then
									local A;
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A]();
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								end
							elseif (Enum <= 336) then
								if (Enum > 335) then
									local A;
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								else
									Stk[Inst[2]] = Stk[Inst[3]] / Inst[4];
								end
							elseif (Enum > 337) then
								local B;
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								local A;
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							end
						elseif (Enum <= 345) then
							if (Enum <= 341) then
								if (Enum <= 339) then
									local A;
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									VIP = Inst[3];
								elseif (Enum > 340) then
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local A;
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = {};
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								end
							elseif (Enum <= 343) then
								if (Enum > 342) then
									local Edx;
									local Results, Limit;
									local B;
									local A;
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if not Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local A;
									A = Inst[2];
									Stk[A](Stk[A + 1]);
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Env[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] / Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									do
										return Stk[A](Unpack(Stk, A + 1, Inst[3]));
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									do
										return Unpack(Stk, A, Top);
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									do
										return;
									end
								end
							elseif (Enum > 344) then
								local A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							else
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3] ~= 0;
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
							end
						elseif (Enum <= 348) then
							if (Enum <= 346) then
								local B;
								local A;
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								VIP = Inst[3];
							elseif (Enum > 347) then
								local A = Inst[2];
								do
									return Unpack(Stk, A, Top);
								end
							else
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							end
						elseif (Enum <= 350) then
							if (Enum == 349) then
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								local Edx;
								local Results;
								local B;
								local A;
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results = {Stk[A](Unpack(Stk, A + 1, Inst[3]))};
								Edx = 0;
								for Idx = A, Inst[4] do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results = {Stk[A](Unpack(Stk, A + 1, Inst[3]))};
								Edx = 0;
								for Idx = A, Inst[4] do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results = {Stk[A](Unpack(Stk, A + 1, Inst[3]))};
								Edx = 0;
								for Idx = A, Inst[4] do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							end
						elseif (Enum == 351) then
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							VIP = Inst[3];
						else
							local Edx;
							local Results, Limit;
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
						end
					elseif (Enum <= 365) then
						if (Enum <= 358) then
							if (Enum <= 355) then
								if (Enum <= 353) then
									local A;
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								elseif (Enum > 354) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] / Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] == Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local Edx;
									local Results, Limit;
									local B;
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									B = Stk[Inst[3]];
									Stk[A + 1] = B;
									Stk[A] = B[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								end
							elseif (Enum <= 356) then
								local A = Inst[2];
								local B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
							elseif (Enum > 357) then
								local A;
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Stk[Inst[2]] < Stk[Inst[4]]) then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						elseif (Enum <= 361) then
							if (Enum <= 359) then
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Enum > 360) then
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Inst[4]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								local A = Inst[2];
								local Cls = {};
								for Idx = 1, #Lupvals do
									local List = Lupvals[Idx];
									for Idz = 0, #List do
										local Upv = List[Idz];
										local NStk = Upv[1];
										local DIP = Upv[2];
										if ((NStk == Stk) and (DIP >= A)) then
											Cls[DIP] = NStk[DIP];
											Upv[1] = Cls;
										end
									end
								end
							end
						elseif (Enum <= 363) then
							if (Enum > 362) then
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							else
								local A;
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
							end
						elseif (Enum > 364) then
							local Offset;
							local T;
							local Edx;
							local Results, Limit;
							local A;
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							T = Stk[A];
							Offset = (Inst[4] - 1) * 50;
							for Idx = A + 1, Top do
								T[(Offset + Idx) - A] = Stk[Idx];
							end
						else
							local Edx;
							local Results, Limit;
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
						end
					elseif (Enum <= 372) then
						if (Enum <= 368) then
							if (Enum <= 366) then
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							elseif (Enum > 367) then
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Stk[Inst[2]] ~= Inst[4]) then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						elseif (Enum <= 370) then
							if (Enum == 369) then
								local A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Top));
							else
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							end
						elseif (Enum > 371) then
							Stk[Inst[2]] = Inst[3] ~= 0;
						else
							local A;
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum <= 375) then
						if (Enum <= 373) then
							local A;
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						elseif (Enum == 374) then
							local A;
							Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
						else
							local Edx;
							local Results, Limit;
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum <= 377) then
						if (Enum > 376) then
							local Edx;
							local Results;
							local A;
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A](Stk[A + 1]);
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results = {Stk[A](Stk[A + 1])};
							Edx = 0;
							for Idx = A, Inst[4] do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							VIP = Inst[3];
						else
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum > 378) then
						Stk[Inst[2]] = Upvalues[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Upvalues[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = #Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						do
							return Stk[Inst[2]];
						end
					else
						local B;
						local A;
						A = Inst[2];
						Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						B = Stk[Inst[3]];
						Stk[A + 1] = B;
						Stk[A] = B[Stk[Inst[4]]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = {};
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
					end
				elseif (Enum <= 406) then
					if (Enum <= 392) then
						if (Enum <= 385) then
							if (Enum <= 382) then
								if (Enum <= 380) then
									local Edx;
									local Results, Limit;
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = #Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] % Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] + Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = #Stk[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] % Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] + Stk[Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Top)));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]] % Inst[4];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Results, Limit = _R(Stk[A](Stk[A + 1]));
									Top = (Limit + A) - 1;
									Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A](Unpack(Stk, A + 1, Top));
								elseif (Enum == 381) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									A = Inst[2];
									Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if (Stk[Inst[2]] == Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
									local A = Inst[2];
									Top = (A + Varargsz) - 1;
									for Idx = A, Top do
										local VA = Vararg[Idx - A];
										Stk[Idx] = VA;
									end
								end
							elseif (Enum <= 383) then
								local A;
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							elseif (Enum > 384) then
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							else
								local Results;
								local Edx;
								local Results, Limit;
								local B;
								local A;
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Stk[A + 1]));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results = {Stk[A](Unpack(Stk, A + 1, Top))};
								Edx = 0;
								for Idx = A, Inst[4] do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								VIP = Inst[3];
							end
						elseif (Enum <= 388) then
							if (Enum <= 386) then
								local A;
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Stk[A + 1]);
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Enum > 387) then
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Stk[Inst[2]] == Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							end
						elseif (Enum <= 390) then
							if (Enum > 389) then
								local A;
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							else
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							end
						elseif (Enum == 391) then
							local A = Inst[2];
							local Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							local Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
						else
							local Edx;
							local Results, Limit;
							local A;
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if not Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum <= 399) then
						if (Enum <= 395) then
							if (Enum <= 393) then
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							elseif (Enum > 394) then
								local B;
								local A;
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
							else
								local A;
								Stk[Inst[2]][Inst[3]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Inst[4];
							end
						elseif (Enum <= 397) then
							if (Enum == 396) then
								local A;
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if not Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							else
								local A;
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if (Inst[2] < Stk[Inst[4]]) then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							end
						elseif (Enum > 398) then
							local B;
							local A;
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							B = Stk[Inst[3]];
							Stk[A + 1] = B;
							Stk[A] = B[Stk[Inst[4]]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = {};
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
						else
							Stk[Inst[2]] = #Stk[Inst[3]];
						end
					elseif (Enum <= 402) then
						if (Enum <= 400) then
							if (Inst[2] < Stk[Inst[4]]) then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						elseif (Enum > 401) then
							Stk[Inst[2]] = Inst[3] + Stk[Inst[4]];
						else
							local A;
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
						end
					elseif (Enum <= 404) then
						if (Enum == 403) then
							local Edx;
							local Results, Limit;
							local B;
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							B = Stk[Inst[3]];
							Stk[A + 1] = B;
							Stk[A] = B[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A](Stk[A + 1]);
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							B = Stk[Inst[3]];
							Stk[A + 1] = B;
							Stk[A] = B[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A]());
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A](Unpack(Stk, A + 1, Top));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							do
								return;
							end
						else
							local B;
							local A;
							A = Inst[2];
							Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							B = Stk[Inst[3]];
							Stk[A + 1] = B;
							Stk[A] = B[Stk[Inst[4]]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
						end
					elseif (Enum == 405) then
						local A;
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = {};
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Env[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = {};
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Env[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = {};
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Env[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = {};
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
					else
						local A = Inst[2];
						local Results = {Stk[A](Stk[A + 1])};
						local Edx = 0;
						for Idx = A, Inst[4] do
							Edx = Edx + 1;
							Stk[Idx] = Results[Edx];
						end
					end
				elseif (Enum <= 420) then
					if (Enum <= 413) then
						if (Enum <= 409) then
							if (Enum <= 407) then
								local B;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Enum == 408) then
								local A;
								Stk[Inst[2]] = Env[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							else
								local A = Inst[2];
								local Step = Stk[A + 2];
								local Index = Stk[A] + Step;
								Stk[A] = Index;
								if (Step > 0) then
									if (Index <= Stk[A + 1]) then
										VIP = Inst[3];
										Stk[A + 3] = Index;
									end
								elseif (Index >= Stk[A + 1]) then
									VIP = Inst[3];
									Stk[A + 3] = Index;
								end
							end
						elseif (Enum <= 411) then
							if (Enum == 410) then
								local Edx;
								local Results, Limit;
								local A;
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							else
								local B;
								local Edx;
								local Results, Limit;
								local A;
								A = Inst[2];
								Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
								Top = (Limit + A) - 1;
								Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Top));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Env[Inst[3]];
							end
						elseif (Enum > 412) then
							local Edx;
							local Results, Limit;
							local B;
							local A;
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							B = Stk[Inst[3]];
							Stk[A + 1] = B;
							Stk[A] = B[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Upvalues[Inst[3]] = Stk[Inst[2]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							do
								return;
							end
						else
							local A = Inst[2];
							local Results, Limit = _R(Stk[A](Stk[A + 1]));
							Top = (Limit + A) - 1;
							local Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
						end
					elseif (Enum <= 416) then
						if (Enum <= 414) then
							Stk[Inst[2]] = Inst[3] / Stk[Inst[4]];
						elseif (Enum == 415) then
							VIP = Inst[3];
						else
							Stk[Inst[2]] = Stk[Inst[3]] / Stk[Inst[4]];
						end
					elseif (Enum <= 418) then
						if (Enum > 417) then
							local A;
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if (Inst[2] < Stk[Inst[4]]) then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						else
							local A;
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
						end
					elseif (Enum == 419) then
						local B;
						local A;
						Stk[Inst[2]] = Upvalues[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						B = Stk[Inst[3]];
						Stk[A + 1] = B;
						Stk[A] = B[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Stk[A + 1]);
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Upvalues[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						B = Stk[Inst[3]];
						Stk[A + 1] = B;
						Stk[A] = B[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Stk[A + 1]);
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Env[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						if not Stk[Inst[2]] then
							VIP = VIP + 1;
						else
							VIP = Inst[3];
						end
					else
						local A;
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
					end
				elseif (Enum <= 427) then
					if (Enum <= 423) then
						if (Enum <= 421) then
							local Edx;
							local Results, Limit;
							local B;
							local A;
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							B = Stk[Inst[3]];
							Stk[A + 1] = B;
							Stk[A] = B[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Inst[3];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
							Top = (Limit + A) - 1;
							Edx = 0;
							for Idx = A, Top do
								Edx = Edx + 1;
								Stk[Idx] = Results[Edx];
							end
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						elseif (Enum == 422) then
							local A;
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A]();
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Upvalues[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if (Inst[2] < Stk[Inst[4]]) then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						else
							local B;
							local A;
							A = Inst[2];
							B = Stk[Inst[3]];
							Stk[A + 1] = B;
							Stk[A] = B[Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
							VIP = VIP + 1;
							Inst = Instr[VIP];
							A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							if Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum <= 425) then
						if (Enum == 424) then
							local B = Inst[3];
							local K = Stk[B];
							for Idx = B + 1, Inst[4] do
								K = K .. Stk[Idx];
							end
							Stk[Inst[2]] = K;
						else
							Stk[Inst[2]] = Wrap(Proto[Inst[3]], nil, Env);
						end
					elseif (Enum > 426) then
						local B;
						local Edx;
						local Results, Limit;
						local A;
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
						Top = (Limit + A) - 1;
						Edx = 0;
						for Idx = A, Top do
							Edx = Edx + 1;
							Stk[Idx] = Results[Edx];
						end
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						B = Stk[Inst[3]];
						Stk[A + 1] = B;
						Stk[A] = B[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
						Top = (Limit + A) - 1;
						Edx = 0;
						for Idx = A, Top do
							Edx = Edx + 1;
							Stk[Idx] = Results[Edx];
						end
					else
						local A;
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
					end
				elseif (Enum <= 430) then
					if (Enum <= 428) then
						local B;
						local A;
						A = Inst[2];
						Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						B = Stk[Inst[3]];
						Stk[A + 1] = B;
						Stk[A] = B[Stk[Inst[4]]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
					elseif (Enum > 429) then
						local A;
						Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Upvalues[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						if (Stk[Inst[2]] ~= Stk[Inst[4]]) then
							VIP = VIP + 1;
						else
							VIP = Inst[3];
						end
					else
						local Results;
						local Edx;
						local Results, Limit;
						local B;
						local A;
						Stk[Inst[2]] = Upvalues[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						B = Stk[Inst[3]];
						Stk[A + 1] = B;
						Stk[A] = B[Inst[4]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Results, Limit = _R(Stk[A](Stk[A + 1]));
						Top = (Limit + A) - 1;
						Edx = 0;
						for Idx = A, Top do
							Edx = Edx + 1;
							Stk[Idx] = Results[Edx];
						end
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Results = {Stk[A](Unpack(Stk, A + 1, Top))};
						Edx = 0;
						for Idx = A, Inst[4] do
							Edx = Edx + 1;
							Stk[Idx] = Results[Edx];
						end
						VIP = VIP + 1;
						Inst = Instr[VIP];
						VIP = Inst[3];
					end
				elseif (Enum <= 432) then
					if (Enum == 431) then
						Stk[Inst[2]] = not Stk[Inst[3]];
					else
						local Edx;
						local Results, Limit;
						local A;
						Stk[Inst[2]] = Upvalues[Inst[3]];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						Stk[Inst[2]] = Inst[3];
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
						Top = (Limit + A) - 1;
						Edx = 0;
						for Idx = A, Top do
							Edx = Edx + 1;
							Stk[Idx] = Results[Edx];
						end
						VIP = VIP + 1;
						Inst = Instr[VIP];
						A = Inst[2];
						Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
						VIP = VIP + 1;
						Inst = Instr[VIP];
						if Stk[Inst[2]] then
							VIP = VIP + 1;
						else
							VIP = Inst[3];
						end
					end
				elseif (Enum > 433) then
					local Edx;
					local Results, Limit;
					local A;
					Stk[Inst[2]] = Upvalues[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
					Top = (Limit + A) - 1;
					Edx = 0;
					for Idx = A, Top do
						Edx = Edx + 1;
						Stk[Idx] = Results[Edx];
					end
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
				else
					local A;
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Stk[Inst[3]];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					Stk[Inst[2]] = Inst[3];
					VIP = VIP + 1;
					Inst = Instr[VIP];
					A = Inst[2];
					Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
				end
				VIP = VIP + 1;
			end
		end;
	end
	return Wrap(Deserialize(), {}, vmenv)(...);
end
return VMCall("LOL!0C042Q0003063Q00737472696E6703043Q006368617203043Q00627974652Q033Q0073756203053Q0062697433322Q033Q0062697403043Q0062786F7203053Q007461626C6503063Q00636F6E63617403063Q00696E7365727403043Q007479706503073Q0067657467656E7603083Q00D7D6D526F2B2C81003083Q007EB1A3BB4586DBA7030C3Q005F4369656D6E79487562554903023Q005F47030C3Q004369656D6E79436F7265554903053Q007063612Q6C03063Q0027A35B1FB22103073Q002654D72976DC46028Q00030A3Q006C6F6164737472696E6703053Q004417201EFB03053Q009E3076427203083Q009B083115569AD28F03073Q009BCB44705613C5022Q00904E9ADFFA4103073Q0061FC1BD97F51C103083Q009826BD569C201885023Q00FDDE0DCE4103083Q00DF718079DA7E8B6303043Q00269C37C703163Q00AB7479251D6DC547A9757327174BF945AF33763B1C7A03083Q0023C81D1C4873149A03093Q00318AF3E0B90500359A03073Q005479DFB1BFED4C03073Q009F578988355F3403083Q00A1DB36A9C05A305003043Q0067616D65030A3Q004765745365727669636503073Q00794E013C4C501303043Q004529226003113Q008EC6C7060B28BDD7D20E313FB3D1D60D0703063Q004BDCA3B76A62030A3Q0030AF8504DC10AC8234DC03053Q00B962DAEB5703103Q00FE2F22F4F7A4DB2933D5DBB8DD3524E303063Q00CAAB5C4786BE03093Q001ECE3E833AD12D8B2C03043Q00E849A14C03083Q0097D045550AB2D74503053Q007EDBB9223D030B3Q0024DA4A624D72E1F105CD5B03083Q00876CAE3E121E179303053Q0085FD2BDF0B03083Q00A7D6894AAB78CE53030B3Q004C6F63616C506C6179657203083Q004765744D6F75736503093Q0043726561746548756203083Q002017B42E2917B42E03043Q004B6776D903073Q00E355303CB611C303063Q007EA7341074D903093Q00EF2F2D858711F3DA3A03073Q009CA84E40E0D47903093Q004855425F5449544C4503073Q0031EBB7DD0EE1AB03043Q00AE678EC52Q033Q0007660F03073Q009836483F58453E03093Q00E0CBE95BD8C1C559CD03043Q003CB4A48E03043Q00456E756D03073Q004B6579436F6465030C3Q005269676874436F6E74726F6C03073Q007F4B0C0726E01703073Q0072383E6549478D030C3Q009BE0DEC9B6F0F3D1BA2QCECD03043Q00A4D889BB030D3Q00F6EF22B1A9EC0FFBE827BBB2FB03073Q006BB28651D2C69E030A3Q00335C97E1F21D3CDBC3F303053Q00CA586EE2A6030E3Q0046696E6446697273744368696C6403093Q00EE0E8BF9EFD50A8CE303053Q00AAA36FE297030E3Q002335BF375A320F043EB12C47382703073Q00497150D2582E57030E3Q00B329C01DF3840AD81CE49525C21C03053Q0087E14CAD72030A3Q0066C538F90A46CE39D90003053Q006427AC55BC010003073Q008C71B4AD3CA97D03053Q0053CD18D9E0030B3Q00C5C4C038F4C48D11E92QC603043Q005D86A5AD03063Q009FFBCCE93FD703083Q001EDE92A1A25AAED2030A3Q00D7477702F1637F1FF64B03043Q006A852E1003073Q0079297ECC5B524C03063Q00203840139C3A03043Q0072CDE45203073Q00E03AA885363A92030A3Q00785F46DC7C94B70A4B4203083Q006B39362B9D15E6E7030A3Q00F78406F0ABE8C0C9981E03073Q00AFBBEB7195D9BC03093Q001DA68C7FF7707B37B603073Q00185CCFE12C83192Q0103063Q006ADAB56A344B03063Q001D2BB3D82C7B026Q00644003093Q009CD02D7FB0D62F58B503043Q002CDDB940026Q001C40030A3Q0020EE452Q7219C3414C6703053Q00136187283F025Q00908A40030C3Q008F553E0C2E3DA27F3B3E2C3A03063Q0051CE3C535B4F030B3Q006FA2DD5B28CD42B64B80FF03083Q00C42ECBB0124FA32D03103Q00992B733723F5E0AA27590C25F9EDBD2603073Q008FD8421E7E449B030D3Q008BC100E2C2ADD8F3AFEB1FCED203083Q0081CAA86DABA5C3B7030B3Q0003513AF1D91AE9305D11FE03073Q0086423857B8BE74030A3Q001D38048B0BEE253C3F2503083Q00555C5169DB798B41030F3Q00DCA6444A4CD6F3B4605779DBF4B04403063Q00BF9DD330251C030D3Q00FE0AE0130AD611F32F39DE13F103053Q005ABF7F947C026Q005940030F3Q0055862002798B1E057D8327146CAA3D03043Q007718E74E025Q00405F40030C3Q00B028B645D056149000AA4ED903073Q0071E24DC52ABC20030D3Q001B03E0BA7A24F1A6351AE2B02803043Q00D55A7694030D3Q00713BB946625D28A753596B2DA003053Q002D3B4ED436026Q002840030C3Q002457918C833A9EE40257858E03083Q00907036E3EBE64ECD030A3Q00803C1DFDD65E97211CE803063Q003BD3486F9CB0026Q002440030B3Q007D93F12C4882D03D4B82E703043Q004D2EE783026Q001840030D3Q00895DBA45B440934EBB56BA45BE03043Q0020DA34D603093Q007D1E3DADFFA463757803083Q003A2E7751C891D025025Q00806140030A3Q0018853CA9A7A9062A9E2403073Q00564BEC50CCC9DD03043Q005A44768103063Q00EB122117E59E030F3Q0063B3CDBE5EAEE9B24499C9BA5EB9C403043Q00DB30DAA1030D3Q00D778704CD55BD0F6747840D85B03073Q008084111C29BB2F030F3Q00323B0A3F531505073651223A03395603053Q003D6152665A030E3Q009F27A74EC943370EA221B94EEC7803083Q0069CC4ECB2BA7377E03103Q0096A32F1B1D10EE56ABA5311B3016C24603083Q0031C5CA437E7364A7030E3Q000452D32C8E42773055D03B85707803073Q003E573BBF49E036030E3Q00D310F3CEE007E8ECE903F8C5E20603043Q00A987629A030A3Q00FF652D53FA36DAE0723D03073Q00A8AB1744349D5303073Q00D874F3B904219303073Q00E7941195CD454D030E3Q00B4B5CEFC50FA9283C2F756E6ADB403063Q009FE0C7A79B37025Q00804640030F3Q00C3E135D5F0F62EFA2QF238FDF9FF2503043Q00B297935C030C3Q00AFF54D3F0169748DFF40371603073Q001AEC9D2C52722C030A3Q000926D456390AD04B3E2603043Q003B4A4EB5030B3Q0004DD4D5BAA36FE546EBC3503053Q00D345B12Q3A030E3Q0094ED78F8FAE8B8E976E72QC4B3E003063Q00ABD785199589030C3Q00C4C637F7F670B302C2DA37ED03083Q002281A8529A8F509C03123Q00A6BA32065B688089BE100444419BABB33E0E03073Q00E9E5D2536B282E03073Q00E2503BDB16CE4C03053Q0065A12252B603153Q00CB0558F3C8CD973AE40457FBF8ED8E21FA2358F3DE03083Q004E886D399EBB82E203053Q000937F0E53B03043Q00915E5F9903113Q00DEC515D85D91F4C118E15CB6F3DE24D65A03063Q00D79DAD74B52E03143Q0016BC8AFFC91AA19FFED33BB1BFE0DB3BA7BBF1CE03053Q00BA55D4EB9203143Q00E18917F32AC651C5891AF73EE64CF68004F93CFA03073Q0038A2E1769E598E030A3Q007916D08A2CD95E09C5AB03063Q00B83C65A0CF4203063Q0014916C9E3E9A03043Q00DC51E21C03093Q0036C692D8E5D51DD09003063Q00A773B5E29B8A03073Q00C731F7727A7CC303073Q00A68242873C1B11030C3Q006159DE5D354546DA7D12455803053Q0050242AAE15030B3Q006B03275B5C1D38686C112503043Q001A2E705703093Q009C30BB43BABE55BBB703083Q00D4D943CB142QDF25030B3Q009F9EB8F6B39EBCD3B48EAD03043Q00B2DAEDC803093Q0093A6F6E3A2B4F2C5A503043Q00B0D6D586030A3Q00D1BEA6E0BA575AF1BFA503073Q003994CDD6B4C836030A3Q0037EE2519770AD93C276203053Q0016729D5554025Q00C09240030E3Q00E1D803F755F9BFEFC51CC756F3AC03073Q00C8A4AB73A43D96030D3Q009BE7136C84B0FB1140A0ACF11403053Q00E3DE946325030A4Q005A5DE1D83A5F74D9CF03053Q0099532Q3296030D3Q006E7E7C0B40A2415878673A5C9D03073Q002D3D16137C13CB030C3Q00F21A02E2317EB8D11E04FB0703073Q00D9A1726D956210030B3Q002128376B8C6617241C73A803063Q00147240581CDC030C3Q00172EE497F7DCB2232FD3B9FD03073Q00DD5161B2D498B003073Q00EEF514F609C2E903053Q007AAD877D9B030A3Q00A2D40CB53D23C183C91403073Q00A8E4A160D95F5103053Q00F5DE08532803063Q0037BBB14E3C4F03093Q000CC04BE264C38923CA03073Q00E04DAE3F8B26AF030C3Q00A7544B3A8B4C7B2F8967771803043Q004EE4213803093Q00ED7FBF0697CF589D3503053Q00E5AE1ED263025Q00805640030C3Q0028FD8354E918371AEF8A54E903073Q00597B8DE6318D5D03093Q00C470FA07235AF674F203063Q002A9311966C70026Q004740030C3Q0022A72E6DE8CD01A72F73E2EC03063Q00886FC64D1F8703083Q002F08A444B2CF12B003083Q00C96269C736DD847703013Q0056030A3Q00940D80330D062QBC098703073Q00CCD96CE3416255025Q00405540030A3Q0078CFECC022C15CCFF0E103063Q00A03EA395854C03063Q00F0AC1404C6CF03053Q00A3B6C06D4F03013Q005803083Q00122A19F3E531230403053Q0095544660A0025Q00C0524003073Q0011080BC72D0B1D03043Q008D58666D03043Q00915BC56003083Q00A1D333AA107A5D3503063Q00D5A1B124F2BE03043Q00489BCED2030C3Q0067744007004A75430A3C517403053Q0053261A346E030A3Q00790233496A122B49591303043Q002638774703093Q00D2FA4CD91642FCE24803063Q0036938F38B64503093Q00F78FEB40ECC28EF25903053Q00BFB6E19F2903083Q0008133B5DAA92D02A03073Q00A24B724835EBE7030D3Q00AF3D57EA72179E3D76E35D058903063Q0062EC5C248233030D3Q00861503B94E8BBD35A71209A85603083Q0050C4796CDA25C8D503073Q00217D16766A088103073Q00EA6013621F2B6E03073Q00250D5BCABF7D8503073Q00EB667F32A7CC1203063Q00436F6C6F723303073Q0066726F6D524742025Q00606D40025Q0040504003043Q0073B8F42D03063Q004E30C1954324025Q00E06A40025Q00E06F4003043Q001C178D1D03053Q0021507EE078026Q006E4003043Q00CBA70FC003053Q003C8CC863A4026Q00694003063Q00B1FD0B2AA79303053Q00C2E7946446025Q00E0654003053Q007144C8B7F303063Q00A8262CA1C396025Q00A06E40025Q00406F4003043Q00A3EE876103083Q0076E09CE2165088D6025Q00805140025Q0020674003023Q0069C103043Q00E0228E39025Q00206240026Q00494003073Q00FDB5CCD060FE5303083Q006EBEC7A5BD13913D03043Q00F9F276E603063Q00A7BA8B1788EB03043Q0036BC850803043Q006D7AD5E803043Q00C9F8AE3403043Q00508E97C203063Q0035CF784006D203043Q002C63A61703053Q004BFF20223603063Q00C41C97495653030B3Q00D00224159059585AFC002203083Q001693634970E2387803093Q00957AF7E688F854EBF803053Q00EDD8158295030A3Q00B0475857A4E451975D5A03073Q003EE22E2Q3FD0A903073Q00C91C53973E013B03083Q003E857935E37F6D4F03013Q004503013Q005103013Q004303063Q00311825F4CFBD03073Q00C270745295B6CE03013Q005A03013Q004603063Q0018A45B19D9F103073Q006E59C82C78A08203043Q0083C64A4203083Q002DCBA32B26232A5B030A3Q00E795CC26959D5BC096D303073Q0034B2E5BC43E7C903103Q0009545D05F9532A25735F0BE36C22335503073Q004341213064973C03073Q00FCEBA1CBF6CCF303053Q0093BF87CEB803043Q00B729ABC403073Q00D2E448C6A1B833030A3Q001A46E41561FA395BE01F03063Q00AE5629937013030C3Q0077058B1F090006AE492C880C03083Q00CB3B60ED6B456F71030D3Q00161FABE925DCD83313BECD34F703073Q00B74476CC815190030D3Q002FB864EB4BB00BBE7FE81D871C03063Q00E26ECD10846B03163Q00DBCCF3D055E2CCEED84DAB8BC1D755E28ECCD642E08A03053Q00218BA380B9030C3Q006559139E615D08D1545110C703043Q00BE373864030B3Q0077A32B1F0AF0DC589B330E03073Q009336CF5C7E738303083Q0022323671187A083503063Q001E6D51551D6D030C3Q00DA7F51BB2F9EB3BF5246B32103073Q009C9F1134D656BE030B3Q009DE0B1B5AAAF9EB3A2E0AF03043Q00DCCE8FDD03063Q00AE782C1BCCC403073Q00B2E61D4D77B8AC03073Q00C7BF031575F7E203063Q009895DE6A7B1703043Q00F327FB4603053Q00D5BD46962303043Q006D547A2Q03043Q00682F351403023Q00806A03063Q006FC32CE17CDC03063Q00434672616D652Q033Q006E6577025Q00D07BC0026Q003740025Q00C071C003043Q00F6470D7603063Q00CBB8266013CB03113Q001E667701FD317C6901860C637148C2353A03053Q00AE5913192103023Q000C3403073Q006B4F72322E97E7025Q00207E40026Q004840025Q007083C003043Q0017A7B82C03083Q00A059C6D549EA59D703133Q006F64BABEF6407EA4BE8D6C7EA3F0CD417DB8B703053Q00A52811D49E03023Q00C6FF03053Q004685B96853025Q002882C0026Q002040026Q0087C003043Q002A44492F03053Q00A96425244A031A3Q00288EA5584DAAA7540992AF102195AF5F12C7EA65108FAB5C0CCE03043Q003060E7C203023Q00EB7C03083Q00E3A83A6E4D79B8CF025Q00308DC0026Q003CC0025Q00D0814003043Q00553DB24503083Q00C51B5CDF20D1BB1103183Q002B56C4F34E72C6FF0A4ACEBB224DCEF4111F8BD80A4BDAB203043Q009B633FA303023Q00A1F703063Q00E4E2B1C1EDD9025Q001070C0026Q003640025Q00C054C003043Q001AB12EE303043Q008654D043030A3Q0035A59459538D94511CBE03043Q003C73CCE603023Q00C41C03043Q0010875A8B025Q00C05640025Q009074C003043Q007A750B3603073Q0018341466532E34030E3Q00F4202Q2D0CC16F12300ED0262E2A03053Q006FA44F414403023Q00E5FF03063Q008AA6B9E3BE4E025Q008070C0026Q005CC003043Q00E575C83203073Q0079AB14A557324303083Q00EE37AA26B016C73403063Q0062A658D956D903023Q00D5D003063Q00BC2Q961961E6025Q00405A40025Q00507EC003043Q00F488520703063Q008DBAE93F626C030C3Q00D9E523B265D7E338B820E2F903053Q0045918A4CD603023Q0053E903063Q007610AF2QE9DF026Q0053C0025Q00E083C003043Q00A58538BE03073Q001DEBE455DB8EEB03063Q001ED5A9D4794103083Q00325DB4DABD172E4703023Q00FD8203073Q0028BEC43B2C24BC026Q008BC0025Q002062C003133Q00076DD5B3F230203941D5A1F73D2C2E48D3A6C703073Q006D5C25BCD49A1D030C3Q003FC9ADD1341A25FDA9CC236703063Q003A648FC4A351030E3Q00216F26A7365CE84E3B502EAC2D7403083Q006E7A2243C35F2985030A3Q004E835E5CD979A75E58EB03053Q00B615D13B2A03123Q00E605852613BBA158C90B24ACF776C8102E8303063Q00DED737A57D4103123Q0017F5C90FF0CDE8070ED0D408F7CDAD790BEC03083Q002A4CB1A67A92A18D031A3Q00F4D245F55D79B08809CB3454A49817CB753696AD45EF747BAAB703063Q0016C5EA65AE1903113Q001600A4DF62A6D4872107ADD362A8C2881003083Q00E64D54C5BC16CFB703193Q00AB4486C7B8A0F321F017C7F0BFA9FF21FE01C8BCADACFD3AC403083Q00559974A69CECC19003073Q009FD244B5E8059903063Q0060C4802DD384030E3Q0060CD406DDBA9B8DD75AC7652DD9203083Q00B855ED1B3FB2CFD403053Q00337524783503043Q003F683969030E3Q0059D7F40430AB89634BA6A94904BA03043Q00246BE7C403053Q00669497A06003043Q00E73DD5C2030D3Q0050FD7D4828981A3328A0307C3403043Q001369CD5D03083Q00922CDB8038A50DE303053Q005FC968BEE1030F3Q00F98BFAEAAACAC6C2AA8BE0C3A2C4FC03043Q00AECFABA1030B3Q00D6D801FAF6C3E1F10EF8C503063Q00B78D9E6D939803123Q007A49DD2A2000E8182006E5076C28EB01233403043Q006C4C6986030E3Q00D0F6A4F3C9EECABFA1E3EAD6BADC03053Q00AE8BA5D181030B3Q009881EBCED2435D79B0B8DF03083Q0018C3D382A1A6631003093Q007D20E125501D430DD403063Q00762663894C3303073Q00C6160C081321C003063Q00409D4665726903073Q0044726177696E6703053Q0054A9A5EF1503053Q007020C8C78303083Q00394359AAC7AA362D03073Q00424C303CD8A3CB03083Q00BC9377F04BC72BB403073Q0044DAE619933FAE030A3Q008F385A4BBEB924565FA503053Q00D6CD4A332C030A3Q004272696768746E652Q7303093Q00D940EDFF7CCE45EFF903053Q00179A2C829C03093Q00436C6F636B54696D6503073Q0030ABAFA7331D0503063Q007371C6CDCE5603073Q00416D6269656E74030E3Q00AB42EA5E8B58EC7B8955F75F8A4303043Q003AE4379E030E3Q004F7574642Q6F72416D6269656E74030D3Q009385DF2C3DA106BC88D4212BBE03073Q0055D4E9B04E5CCD030D3Q00476C6F62616C536861646F777303063Q006C578FC7445C03043Q00822A38E803063Q00466F67456E6403083Q00CCBA23D0543EF8A103063Q005F8AD544832003083Q00466F675374617274030D3Q0043752Q72656E7443616D657261030B3Q004669656C644F665669657703083Q00496E7374616E636503063Q000C27AD47733803053Q00164A48C12303043Q004E616D6503113Q000F70E1552260C0590476EB5C0F71E5553F03043Q00384C198403063Q00506172656E74030D3Q0052617963617374506172616D73030A3Q0046696C7465725479706503113Q005261796361737446696C7465725479706503073Q004578636C756465030B3Q0049676E6F7265576174657203063Q00EFC490724AC903053Q0026ACADE21103063Q006E183EEC411403043Q008F2D714C03043Q0094B1123903043Q005C2QD87C03063Q00783BBE43F15E03053Q009D3B52CC2003093Q00546869636B6E652Q73026Q00F83F03083Q004E756D5369646573026Q00504003063Q0046692Q6C6564026Q00F03F026Q00324003063Q00526164697573026Q00104003093Q0043726561746554616203063Q00A4EAE2DB0CB203063Q00C6E5838FB96303013Q004103073Q006785BB665080BB03043Q001331ECC803083Q00D338E0B2E9BFF02303063Q00DA9E5796D78403013Q004D030D3Q00D811D4E037368DBD5EF4EB252103073Q00AD9B7EB982564203103Q004372656174654D6F64756C654361726403043Q00CBA7B7C203063Q008C85C6DAA7E803173Q009427B97F8BA16EFC5E85B82BA67CC4F36E997291A62BFD03053Q00E4D54ED41D03043Q00A349A50603053Q008BE72CD66503373Q00EAE2095104B97106CBEA025713A53819D7AF124C11B23A1FD7E8464919A53956CAFB0F5D1BA87102D8FD015B04F17756DFE60A4A15A32203083Q0076B98F663E70D15103093Q0074713AD5B21C083B5403083Q00583C104986C5757C03093Q0079E4F1DC4851E6D7C603053Q0021308A98A8030A3Q0041696D456E61626C656403093Q005D181359C03975133403063Q005712765031A103083Q006906CAA1BE481BDE03053Q00D02C7EBAC0030E3Q00412Q6444726F70646F776E526F7703083Q00D613A98639F3CD4B03083Q002E977AC4A6749CA903073Q00C4E44B5AD0E0F403053Q009B858D267A03083Q000D23B8017F7EB73103073Q00C5454ACC212F1F030C3Q00D14648C7D8464EC7C04E489303043Q00E7902F3A027Q0040030C3Q00412Q64546F2Q676C65526F77030D3Q0081CCD37613248F0DB3CADD700C03083Q0059D2B8BA15785DAF03093Q0041696D537469636B79030D3Q00412Q645374652Q706572526F77030A3Q00905A71D7762EF17553E303063Q005AD1331CB519026Q003440025Q00C0824003063Q0041696D464F56031E3Q00E37658E1ABD87552FDAC903306B38CDE7A47A2FF832B0ADDB2DF7443E6F603053Q00DFB01B378E026Q003E4003093Q0041696D536D2Q6F7468030C3Q0009BAD6F500B2DDA125B5CDB003043Q00D544DBAE025Q0088A340030A3Q0041696D4D617844697374030A3Q003CE12FEB6AE6377A08EB03083Q001F6B8043874AA55F030C3Q0041696D57612Q6C436865636B03143Q00F1EFF24253B498C3F22Q42BADDECBC056AFFF7A103063Q00D1B8889C2D21030B3Q0041696D49676E6F72654B4F03193Q002ECF7B07AA0288561ABD10883A488808C47C0BBD47FC7009B503053Q00D867A81568030D3Q0041696D49676E6F72654372657703113Q0051AA4DAB6AA8038277BF40A17EA446A87C03043Q00C418CD23030B3Q0041696D49676E6F72652Q4603133Q001A8AF1012B9FA3353A99E2002BCBCC142C82F703043Q00664EEB83030C3Q00546172676574537472616665030D3Q00C93A2645413CF706FB2A3D515403083Q00549A4E54242759D7030A3Q0053747261666544697374030C3Q00CEF5445903F8A1654800F8E503053Q00659D813638030B3Q0053747261666553702Q656403043Q0033A887AE03063Q00197DC9EACB43031F3Q0049E61D071D240770FB164352673277E0114E38281072B42A0607281F6FF10A03073Q007319947863744703043Q002838AA2703053Q00216C5DD94403423Q00FA5EB5A29B5BA8A3DC0B2QA2D65BA4A3C84AB5A4D445E1E69B5BAEBED25FA8A2D54AADEDDF42B2BDD74AA2A8D64EAFB99B5DA4A1D448A8B9C20BB3A8C844ADBBDE5903043Q00CDBB2BC103093Q00D67316ECE97B11DCF603043Q00BF9E126503083Q00E0DB97B6A1C1C68303053Q00CFA5A3E7D7031A3Q00E3F7F854287586D4F640217DC3F7ED161462C3FDF0553079C9F703063Q0010A62Q993644030A3Q0041696D5072656469637403143Q00F3A6D4497411F0DCB480762624FDDBB0D44F3B2F03073Q0099B2D3A0265441030F3Q004175746F50696E675072656469637403163Q00B202542CC23B482E8602593FC238592A8E0E1A63C74203043Q004BE26B3A030D3Q004175746F50696E675363616C6503163Q0075DF1F6F10CE8D68CC147E18C1D951D11F3A59CFDE1103073Q00AD38BE711A71A2025Q00C07240030F3Q004D616E75616C507265646963744D73030D3Q00F9DB3E0AFBDDDB3F45DAC4DA2803053Q0097ABBE4D6503173Q00E426EAE9D26806D56FD7AFFE6E0ED16FB0B1A8335B946603073Q006BA54F98C9981D026Q0049C0026Q005440030D3Q004A756D704F2Q6673657450637403043Q00794FE5CE03063Q001F372E88AB3403173Q00E221D0F1DF3C9CD5D8259CB2911CCEFDD62FD9E6D327C803043Q0094B148BC03043Q0082B344D003043Q00B3C6D63703463Q00D8032Q7D5693D7197C5E44DDF40077640BD4F518537F4893BB4C476641D2E4095F7950C0F53C7D656C81B047325B4AC6E3093C5E4CC7B00D71644AC0E34C737A4993F7197C6503063Q00B3906C12162503093Q00EEA208BAD8CFB7188103053Q00AFA6C37BE903093Q00C6CC545DF9EECE724703053Q00908FA23D29030D3Q0053696C656E74456E61626C656403093Q00CFDD3E58738934E5D703073Q005380B37D3012E703083Q0078AFE3DC491A58B303063Q007E3DD793BD27030A3Q004BF6114076EB5D6357C903043Q0025189F7D03093Q0053696C656E74464F56030F3Q00E9AF7947D4B2356AD3B23572DBB46103043Q0022BAC61503153Q00CB01C958CCEC48ED54D6B82BCD5CCCFB0D851587B103053Q00A29868A53D030F3Q0053696C656E744869744368616E636503113Q00FE26BE787EF18D1FA07874ECCE3BBB727E03063Q0085AD4FD21D10030D3Q0053696C656E745072656469637403113Q00BE75E12E8368AD1C8C70E16BAE74E8288603043Q004BED1C8D030F3Q0053696C656E7457612Q6C436865636B03153Q00EF56C0B4210FA7C8DB51C3A32A5BCCEFD35CC7B42B03083Q0081BC3FACD14F7B87030E3Q0053696C656E7449676E6F72654B4F03193Q0073EDEAC84EF0A6E447EAE9DF45A4C5DF45F3A68200D0E3CC4D03043Q00AD20848603103Q0053696C656E7449676E6F726543726577030A3Q007A0901E8A934DF4C141C03073Q00AD2E7B688FCE51030E3Q005472692Q676572456E61626C6564030B3Q00800F2B8D428613F436279303073Q0061D47D42EA25E303123Q00BEF1BF32198FF1F6111B86E2AF755687F0FF03053Q007EEA83D655030E3Q005472692Q67657244656C61794D7303113Q00B0C7405D4881C709724A85D109754188CC03053Q002FE4B5293A030F3Q005472692Q676572486561644F6E6C7903043Q0088FDD43E03073Q007FC69CB95B635003183Q00C516CDE9A219792QFD1BC1E3E74311D7F212C0F9A0032D9703083Q00BE957AAC90C76B5903043Q001600E2FD03053Q009E5265919E03393Q0044F610195177F64F01457CF2423E4D77F60E1F4378EA42154C71F311565379EA0A565075FF0F596F5FB116175677FB1656477FF20D044D7EF903053Q0024109E627603093Q00E817D0C84FE133E6C803083Q0085A076A39B38884703093Q00DFAC78E6BF1EB9D9AC03073Q00D596C21192D67F030C3Q004368616D73456E61626C656403093Q0034A787DC47AAA5331F03083Q00567BC9C4B426C4C203083Q00D2F0C9AEF9ECDCAB03043Q00CF9788B9030A3Q008C8638967C385CA7872D03073Q0011C8E348E21418030B3Q00934E17D8DBB1DBF7B54C1E03083Q009FD0217BB7A9918F030A3Q00D453343AB279373AFD4803043Q0056923A58030D3Q0077CAFECCA7E733BA7BD0E6CFBC03083Q009A38BF8AA0CE895603153Q00A050F98B3C0E93CD884AE5866E3F8FCF9F19BDC23503083Q00ACE63995E71C5AE103113Q004368616D7346692Q6C5472616E7350637403183Q002DBF92DE21D507EAB2C029D511BA87C02DD501B3C69A6D9203063Q00BB62CAE6B24803143Q004368616D734F75746C696E655472616E73506374031C3Q0006EEA8340A09E8A3384628E6AC240A00E2B0395C24A190315826E4B003053Q002A4181C45003143Q004368616D73486967686C6967687454617267657403043Q002C4B50DF03083Q008E622A3DBA77676203173Q0008B303113DAD422D0B8F424E78962Q0C31BC031C37AD1103043Q006858DF6203043Q0060F2F1CD03063Q008D249782AE62033F3Q00D65E8D2E8B68CC08963AC0029C7FD141C452F24DC23AE31F8975D04D867BD01EC83AC5188A3ACA08887E8E4DAF34ED4D976EC3198136821E8A7BD2018D74C703043Q006DE41AA203093Q0076E4EE4BF7EF4AE6F503063Q00863E859D188003093Q002EAB13CD26B0DA28AB03073Q00B667C57AB94FD1030A3Q00457370456E61626C656403093Q00DC89C27F0146F482E503063Q002893E781176003083Q0050E09C44B5A8D97103073Q00BC1598EC25DBCC03053Q0062E62F095303043Q006C20895703063Q00457370426F7803103Q0089E712A82AEB0B7BA5F040953BE0475C03083Q0039CA8860C64F992B03093Q00457370436F726E657203053Q008522A7A29E03073Q0098CB43CAC7EDC703073Q004573704E616D65030A3Q00D246A1030B7D39C4FB5103083Q00869A23C06F7F1519030C3Q004573704865616C746842617203093Q009934040532929A271B03063Q00B2D846696A40030B3Q0045737041726D6F72426172030B3Q00172E76F289E2D1812F247403083Q00E05F4B1A96A9B5B403093Q00457370576561706F6E03083Q002FD3CB3C45A2750E03073Q00166BBAB84824CC030B3Q0045737044697374616E6365031B3Q00D4A9255A1BF4FD6C7525A992190135C5910F7341DC9E166B39DAF403053Q006E87DD442E03093Q0045737053746174757303073Q00D7240DE8CBA12803073Q005B83566C8BAED3030A3Q004573705472616365727303103Q00DE18885770FA33F83354E83FB9195EFE03053Q003D9B4BD877025Q00C06240030A3Q004573704D61784469737403143Q0037A3BD2B1822D30BA8B9395C49ED08AAAB394A1A03073Q00BD64CBD25C3869030E3Q0045737053686F774B6E6F636B656403043Q000150F02D03043Q00484F319D031B3Q00AE9F07FCABB923BF84B522FCCEF006B39ABC35FCBEB922A989BC2203043Q00DCE8D05103043Q00D1BBF63303073Q00C195DE85504C3A033C3Q00E24F4EC5CF534892E0727992D454412QD5110FC2D4584BDBC5494AD6865C46DF865940C68A1D4EDCD25402D0CA5441D68A1D49C7CA514DC0CF5A47C603043Q00B2A63D2F03093Q00D34BFB49DD37EF49E003063Q005E9B2A881AAA03083Q00A12736B48A3B23B103043Q00D5E45F4603163Q0019B3CD93370BB2CF86783EFBE4AB416A98CB967426BE03053Q00174ADBA2E4030A3Q0053686F7741696D464F5603163Q000AEE49B87B0AEF4AAA352DA660800D79C54FBD3835E303053Q005B598626CF030D3Q0053686F7753696C656E74464F5603143Q0077E6C72153E42656E9CD2253E32945FEC43F1DD503073Q0047248EA85673B0030C3Q0053686F77536E61706C696E6503133Q00ECA97DA8438E444CDBA871AB0AB15809FBAE6603083Q0029BFC112DF63DE36030B3Q0053686F7750726564446F7403153Q008D09F16AE5EB0FC92EA3A827D325B8EB05C826A5B903053Q00CACB46A74A031C3Q000D0FC83A3C1C04CC23743E32CC217035419A73572000CF3B732D0FDB03053Q00114C61BC5303093Q00416E7469426C696E64030A3Q00A332D53B329142A48D3303083Q00C3E547B95750E32B030A3Q0046752Q6C62726967687403063Q00CEF34076E0E703053Q008F809C603003053Q004E6F466F6703113Q009BC4E30618B591D3131ABDC3F1523197E703053Q0077D8B19072030C3Q00437573746F6D43616D464F5603103Q00EA28F447DB28B964E61FB974C825EC4703043Q0022A94999026Q005E4003093Q0043616D657261464F5603043Q0084ED068E03043Q00EBCA8C6B03153Q002D57799BE821F2853F6431ADED67B185217537BAE603083Q00A56C1454C889479703043Q005EB1388B03043Q00E81AD44B03453Q00146F60E9FA320961FCF227597BE6F0774B6BF8F6245A77FBB7154676F1C132457DEBFE235032AEB7305B7DFDF9334C76A8E132457DEBFE235032B6B7631932EEE5324C68ED03053Q00975729128803093Q0073AED9E3E952BBC9D803053Q009E3BCFAAB003083Q006A462348824B5B3703053Q00EC2F3E5329030C3Q00D98F323AA787BA9A303EAF8603063Q00E29AC9405BCA030C3Q0053702Q6564456E61626C656403113Q00E26F0F1947B9817E1C1441FCF259181D4E03063Q00DCA1297D782A026Q003040025Q0080664003093Q0057616C6B53702Q656403183Q009170A31CB331931EB974A44EF450AE17FC5CB51DBF7DA54703043Q006EDC11C0030C3Q004D6163726F456E61626C656403103Q0059783708E477C5A8737E381FAB1CF4BE03083Q00C71419547A8B5791030B3Q006A08DEBC14AA7419D8AB1F03063Q008A2769BDCE7B026Q003940025Q00806B40030A3Q004D6163726F53702Q6564031C3Q003E099D24BECAC3F00803863AFDB987CD1A0B862CF7B6E3F0082FB96403083Q009F7F67E94D9399AF030C3Q00416E7469536C6F77646F776E03173Q002EFEE2A34EC213F5A48055C617B0AC834DDB12FCF7AF0903063Q00AB679084CA2003073Q00496E664A756D70030E3Q00313AFD03500DFC021E36A9241F3F03043Q006C704F8903043Q0042686F7003043Q0011C3792D03083Q00555FA21448CD618903143Q00D6DE67EF0CFEC8B7DB26C54DBE8DD9F229D004E803073Q00AD979D4ABC6D9803044Q000D2BDE03083Q0093446858BDBC34B503393Q00208D99DF5AAA84D403BE8EDC158B82C403C7A9DF1E91ACC90887CBD9149B9FD1148B8EC35AC089C90A8998C31F9BCBF332ADA8FB3FBAB4815303043Q00B07AE8EB03093Q00A874297CF98961394703053Q008EE0155A2F03083Q0051CC3757AA8F807003073Q00E514B44736C4EB030B3Q000F72D8A3D0A4812B72C4E703073Q00E0491EA18395CA030A3Q00466C79456E61626C6564030E3Q00D7E9E810C5EAF657FDE0B17BF4FC03043Q003091859103093Q007C40ACAEE23C5F49B103063Q004C3A2CD58EB103083Q00466C7953702Q656403063Q00E52B112171DB03053Q0018AB44724D03063Q004E6F636C697003043Q00C11C5D5703083Q00CD8F7D3032E7BE6403133Q00E2A81907E0F79FE4818601112QEEDEB6C8A81A03083Q00C2A1C774658183BF03043Q00C821DBAB03063Q00C28C44A8C89703413Q0063EEC12AB550FED92AF446B79524E056F49536E14DF6C569B543F5C12CB851EFDA28E50EBBD624E64ABBC52CF649EEC569B561D3F006DE67C9EA6FB540F7DA26FE03053Q0095229BB54503093Q002BFCC6C914F4C1F90B03043Q009A639DB503083Q00A817FCA1E2890AE803053Q008CED6F8CC003153Q00270C6917462B78140918795809173D48463870150903043Q007866791D030A3Q004175746F52656C6F616403173Q008DF6AD34ECD0AD34A1F3F910A2ECBA30A9E7F915A9E2AB03043Q005BCC83D903093Q004175746F53746F6D7003183Q00EFF141DDFEEEEAC1F24594FBEEFFD8FA15DDB59DD580D01C03073Q009EAE9F35B4D3BD03093Q00416E746953746F6D70030E3Q0071FCFED5379140F2FD9D56A040FC03063Q00D5329D8DBD1703083Q004361736841757261030F3Q00DD2797A83285EB3485E040A5F0218103063Q00C49E46E4C012026Q003840030D3Q00436173684175726152616E6765031A3Q00794A015ECB4F4C020EFA627A3265FC78605B0EEB4F521E5ADC5903053Q00B92A3F712E030D3Q00426C6F636B436865636B65727303083Q00F5D3353056F5FB0A03053Q007BB4BD415903073Q00416E746941666B03063Q0069706169727303043Q00EC8DFDE103053Q00E9A2EC9084031A3Q0086C1F21FA9F94DA6D7BE5CF9C74ABBC7F55A8AFE50A284DC0FA003073Q003FD2A49E7AD99603043Q0017CEE5EF03063Q009853AB968C2903373Q00A4E4902794160992A59736D81E188DF79720945D48A1E98A30DF3F0D96E08027DB094891ED8C23940B1D90E68B32C71E488AE08F23D10903073Q0068E285E353B47B03093Q002B0A3063140237530B03043Q0030636B4303083Q00FBBE6DD1237FDBA203063Q001BBEC61DB04D03083Q00C344FE35BD47E04503063Q002E8F2B9D54C9030C3Q00412Q64416374696F6E526F7703143Q00637D5AC74F1CDA433842CD1F3FC7547942CB501D03073Q00A8371836A23F7303083Q0023FF2C85C2C105EE03063Q00AE779A40E0B203093Q001CEFF0B7E79CA02AEA03073Q00D44F879F2QC7D503163Q005BB5AC076FD2147CA3A14258972B71AFA50775C31D7403073Q007819C0D5273CB703093Q002955364B13001D5D0103043Q002878205F03043Q00840945EA03053Q00EBCA68288F030D3Q002E8415BF048C0EAB0C9F12B62Q03043Q00D96DEB7B03043Q00038C6D5503083Q00DD47E91E3610B0AD032B3Q0007FD48BA74F34CFF26F94DAB3BEE5BFF27F94AAB3DF259AC74E851FF38F35DBE38BC748C1BD21EB93DF05B03043Q00DF549C3E03093Q00FEFDF1EEA032C2FFEA03063Q005BB69C82BDD703083Q005B6BBC547077A95103043Q00351E13CC03153Q00C2ABCE5CC503BE4FE3AFD64DC513AE49E5A3D65E9603083Q003D91CAB839E540CB03043Q006F539F4203043Q00273C32E903133Q00363CA228C21BB3B51F37E31F873CA6AA1434B003083Q00C37A53C34CE248D203043Q00C8DB3AFA03053Q004184B45B9E030A3Q00496E707574426567616E03073Q00436F2Q6E65637403053Q0049646C6564030E3Q00506C6179657252656D6F76696E6703073Q005374652Q70656403123Q0031F0EAC1B9C90713D1E0C3B3E2261CFDEADE03073Q004372998FACD7B003103Q0042696E64546F52656E64657253746570030E3Q0052656E6465725072696F7269747903063Q0043616D65726103053Q0056616C756503093Q0048656172746265617403083Q004F6E556E6C6F616403053Q007072696E7403063Q00666F726D617403203Q00F6802CA8B28E10CCDA972390FFAC0683C98621ED9B8149AAC28C21EDF7C50DCB03083Q00E2ADE345CDDFE06903083Q00504C4143455F4944000B0D2Q001215012Q00013Q00206Q000200122Q000100013Q00202Q00010001000300122Q000200013Q00202Q00020002000400122Q000300053Q00062Q0003000A0001000100049F012Q000A0001001209000300063Q0006FA0003000F00013Q00049F012Q000F000100202F0104000300070006EF000400100001000100049F012Q001000010002A901045Q001209000500083Q00202F010500050009001209000600083Q00202F01060006000A00063D00070001000100062Q006F3Q00064Q006F8Q006F3Q00044Q006F3Q00014Q006F3Q00024Q006F3Q00053Q0012090008000B3Q0012090009000C4Q004C0008000200022Q006F000900073Q00123D010A000D3Q00123D010B000E4Q00840009000B000200069F000800290001000900049F012Q002900010012090008000C4Q00E400080001000200202F01080008000F0006EF000800320001000100049F012Q00320001001209000800103Q00202F01080008000F0006EF000800320001000100049F012Q00320001001209000800103Q00202F0108000800110006EF000800320001000100049F012Q003200012Q0042000800083Q0006EF0008005A0001000100049F012Q005A0001001209000900123Q00063D000A0002000100012Q006F3Q00074Q009601090002000A0006FA0009005A00013Q00049F012Q005A0001001209000B000B4Q007F000C000A6Q000B000200024Q000C00073Q00122Q000D00133Q00122Q000E00146Q000C000E000200062Q000B005A0001000C00049F012Q005A00012Q008E010B000A3Q000E900115005A0001000B00049F012Q005A0001001209000B00164Q006F000C000A4Q004C000B000200020006FA000B005A00013Q00049F012Q005A0001001209000C00124Q006F000D000B4Q0096010C0002000D0006FA000C005A00013Q00049F012Q005A0001001209000E000B4Q007F000F000D6Q000E000200024Q000F00073Q00122Q001000173Q00122Q001100186Q000F0011000200062Q000E005A0001000F00049F012Q005A00012Q006F0008000D3Q0006EF0008005D0001000100049F012Q005D00012Q001B012Q00014Q001200093Q00044Q000A00073Q00122Q000B00193Q00122Q000C001A6Q000A000C000200202Q0009000A001B4Q000A00073Q00122Q000B001C3Q00122Q000C001D6Q000A000C000200202Q0009000A001E4Q000A00073Q00122Q000B001F3Q00122Q000C00206Q000A000C00024Q000B00073Q00122Q000C00213Q00122Q000D00226Q000B000D00024Q0009000A000B4Q000A00073Q00122Q000B00233Q00122Q000C00246Q000A000C00024Q000B00073Q00122Q000C00253Q00122Q000D00266Q000B000D00024Q0009000A000B00122Q000A00273Q00202Q000A000A00284Q000C00073Q00122Q000D00293Q00122Q000E002A6Q000C000E6Q000A3Q000200122Q000B00273Q00202Q000B000B00284Q000D00073Q00122Q000E002B3Q00122Q000F002C6Q000D000F6Q000B3Q000200122Q000C00273Q00202Q000C000C00284Q000E00073Q00122Q000F002D3Q00122Q0010002E6Q000E00106Q000C3Q000200122Q000D00273Q00202Q000D000D00284Q000F00073Q00122Q0010002F3Q00122Q001100306Q000F00116Q000D3Q000200122Q000E00273Q00202Q000E000E00284Q001000073Q00122Q001100313Q00122Q001200326Q001000126Q000E3Q000200122Q000F00273Q00202Q000F000F00284Q001100073Q00122Q001200333Q00122Q001300346Q001100136Q000F3Q000200122Q001000273Q00202Q0010001000284Q001200073Q00122Q001300353Q00122Q001400366Q001200146Q00103Q000200122Q001100273Q00202Q0011001100284Q001300073Q001221011400373Q00122Q001500386Q001300156Q00113Q00024Q001200123Q00122Q001300123Q00063D00140003000100022Q006F3Q00124Q006F3Q00074Q00D400130002000100202F0113000A00390006FA001300BF00013Q00049F012Q00BF00010020E800140013003A2Q004C0014000200020006EF001400C00001000100049F012Q00C000012Q0042001400143Q00202F01150008003B2Q00AE00163Q00064Q001700073Q00122Q0018003C3Q00122Q0019003D6Q0017001900024Q001800073Q00122Q0019003E3Q00122Q001A003F6Q0018001A00024Q0016001700182Q006F001700073Q0012D9001800403Q00122Q001900416Q00170019000200202Q0018000900424Q0016001700184Q001700073Q00122Q001800433Q00122Q001900446Q0017001900024Q001800073Q00123D011900453Q00123F001A00466Q0018001A00024Q0016001700184Q001700073Q00122Q001800473Q00122Q001900486Q00170019000200122Q001800493Q00202F01180018004A00202F01180018004B2Q00D20016001700182Q006F001700073Q00123D0118004C3Q00123D0119004D4Q00840017001900022Q00CC001800073Q00122Q0019004E3Q00122Q001A004F6Q0018001A00024Q0016001700184Q001700073Q00122Q001800503Q00122Q001900516Q0017001900024Q001800073Q00123D011900523Q00123D011A00534Q00840018001A00022Q00D20016001700182Q004C0015000200020006EF001500F80001000100049F012Q00F800012Q001B012Q00013Q0020E80016000B00542Q00AB011800073Q00122Q001900553Q00122Q001A00566Q0018001A6Q00163Q000200202Q0017000B00544Q001900073Q00122Q001A00573Q00122Q001B00586Q0019001B4Q005901173Q00020006FA0017000E2Q013Q00049F012Q000E2Q010020E80018001700542Q0088011A00073Q00122Q001B00593Q00122Q001C005A6Q001A001C6Q00183Q000200062Q0018000F2Q01000100049F012Q000F2Q012Q0042001800184Q0042001900193Q001209001A00123Q00063D001B0004000100032Q006F3Q000B4Q006F3Q00074Q006F3Q00194Q00D4001A000200012Q0042001A001A3Q001209001B00123Q00063D001C0005000100032Q006F3Q000B4Q006F3Q00074Q006F3Q001A4Q00D4001B0002000100063D001B0006000100022Q006F3Q00074Q006F3Q00134Q009D001C3Q00234Q001D00073Q00122Q001E005B3Q00122Q001F005C6Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E005E3Q00122Q001F005F6Q001D001F00024Q001E00073Q00122Q001F00603Q00122Q002000616Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00623Q00122Q001F00636Q001D001F00024Q001E00073Q00122Q001F00643Q00122Q002000656Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00663Q00122Q001F00676Q001D001F00024Q001E00073Q00122Q001F00683Q00122Q002000696Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E006A3Q00122Q001F006B6Q001D001F00024Q001E00073Q00122Q001F006C3Q00122Q0020006D6Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E006E3Q00122Q001F006F6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00713Q00122Q001F00726Q001D001F000200202Q001C001D00734Q001D00073Q00122Q001E00743Q00122Q001F00756Q001D001F000200202Q001C001D00764Q001D00073Q00122Q001E00773Q00122Q001F00786Q001D001F000200202Q001C001D00794Q001D00073Q00122Q001E007A3Q00122Q001F007B6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E007C3Q00122Q001F007D6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E007E3Q00122Q001F007F6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00803Q00122Q001F00814Q0084001D001F0002002082001C001D00704Q001D00073Q00122Q001E00823Q00122Q001F00836Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00843Q00122Q001F00856Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00863Q00122Q001F00876Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00883Q00122Q001F00896Q001D001F000200202Q001C001D008A4Q001D00073Q00122Q001E008B3Q00122Q001F008C6Q001D001F000200202Q001C001D008D4Q001D00073Q00122Q001E008E3Q00122Q001F008F6Q001D001F00024Q001E00073Q00122Q001F00903Q00122Q002000916Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00923Q00122Q001F00936Q001D001F000200202Q001C001D00944Q001D00073Q00122Q001E00953Q00122Q001F00966Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00973Q00122Q001F00986Q001D001F000200202Q001C001D00994Q001D00073Q00122Q001E009A3Q00122Q001F009B6Q001D001F000200202Q001C001D009C4Q001D00073Q00122Q001E009D3Q00122Q001F009E6Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E009F3Q00122Q001F00A06Q001D001F000200202Q001C001D00A14Q001D00073Q00122Q001E00A23Q00122Q001F00A36Q001D001F00024Q001E00073Q00122Q001F00A43Q00122Q002000A56Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00A63Q00122Q001F00A76Q001D001F000200202Q001C001D008A4Q001D00073Q001249011E00A83Q00122Q001F00A96Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00AA3Q00122Q001F00AB6Q001D001F000200202Q001C001D00704Q001D00073Q001249011E00AC3Q00122Q001F00AD6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00AE3Q00122Q001F00AF6Q001D001F000200202Q001C001D00704Q001D00073Q001249011E00B03Q00122Q001F00B16Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00B23Q00122Q001F00B36Q001D001F000200202Q001C001D005D4Q001D00073Q00123D011E00B43Q00123D011F00B54Q0084001D001F00022Q003B011E00073Q00122Q001F00B63Q00122Q002000B76Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00B83Q00122Q001F00B96Q001D001F000200202Q001C001D00BA2Q006F001D00073Q001249011E00BB3Q00122Q001F00BC6Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00BD3Q00122Q001F00BE6Q001D001F000200202Q001C001D005D4Q001D00073Q00123D011E00BF3Q00123D011F00C04Q0084001D001F00022Q00CC001E00073Q00122Q001F00C13Q00122Q002000C26Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00C33Q00122Q001F00C46Q001D001F00024Q001E00073Q00123D011F00C53Q001202002000C66Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00C73Q00122Q001F00C86Q001D001F00024Q001E00073Q00122Q001F00C93Q00122Q002000CA4Q00D7001E002000024Q001C001D001E4Q001D00073Q00122Q001E00CB3Q00122Q001F00CC6Q001D001F00024Q001E00073Q00122Q001F00CD3Q00122Q002000CE6Q001E002000022Q00D2001C001D001E2Q006F001D00073Q001249011E00CF3Q00122Q001F00D06Q001D001F000200202Q001C001D00BA4Q001D00073Q00122Q001E00D13Q00122Q001F00D26Q001D001F000200202Q001C001D00154Q001D00073Q001249011E00D33Q00122Q001F00D46Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00D53Q00122Q001F00D66Q001D001F000200202Q001C001D005D4Q001D00073Q001249011E00D73Q00122Q001F00D86Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00D93Q00122Q001F00DA6Q001D001F000200202Q001C001D00704Q001D00073Q001249011E00DB3Q00122Q001F00DC6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00DD3Q00122Q001F00DE6Q001D001F000200202Q001C001D00704Q001D00073Q001249011E00DF3Q00122Q001F00E06Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00E13Q00122Q001F00E26Q001D001F000200202Q001C001D00704Q001D00073Q001249011E00E33Q00122Q001F00E46Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00E53Q00122Q001F00E66Q001D001F000200202Q001C001D00704Q001D00073Q001249011E00E73Q00122Q001F00E86Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00E93Q00122Q001F00EA6Q001D001F000200202Q001C001D00EB4Q001D00073Q00123D011E00EC3Q00123D011F00ED4Q0084001D001F00020020BE001C001D00704Q001D00073Q00122Q001E00EE3Q00122Q001F00EF6Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00F03Q00122Q001F00F16Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00F23Q00122Q001F00F36Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00F43Q00122Q001F00F56Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00F63Q00122Q001F00F76Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00F83Q00122Q001F00F96Q001D001F00024Q001E00073Q00122Q001F00FA3Q00122Q002000FB6Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00FC3Q00122Q001F00FD6Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00FE3Q00122Q001F00FF6Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E2Q00012Q00122Q001F002Q015Q001D001F00024Q001E00016Q001C001D001E4Q001D00073Q00122Q001E0002012Q00122Q001F0003015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0004012Q00122Q001F0005015Q001D001F000200122Q001E0006015Q001C001D001E4Q001D00073Q00122Q001E0007012Q00122Q001F0008015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0009012Q00122Q001F000A015Q001D001F000200122Q001E000B015Q001C001D001E4Q001D00073Q00122Q001E000C012Q00122Q001F000D015Q001D001F00024Q001E6Q00D2001C001D001E2Q0010001D00073Q00122Q001E000E012Q00122Q001F000F015Q001D001F000200122Q001E0010015Q001C001D001E4Q001D00073Q00122Q001E0011012Q00122Q001F0012015Q001D001F000200122Q001E0013015Q001C001D001E4Q001D00073Q00122Q001E0014012Q00122Q001F0015015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0016012Q00122Q001F0017015Q001D001F000200122Q001E0018015Q001C001D001E4Q001D00073Q00122Q001E0019012Q00122Q001F001A015Q001D001F000200122Q001E001B015Q001C001D001E4Q001D00073Q00122Q001E001C012Q00122Q001F001D015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E001E012Q00122Q001F001F015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0020012Q00122Q001F0021015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0022012Q00122Q001F0023015Q001D001F00024Q001E00016Q001C001D001E4Q001D00073Q00122Q001E0024012Q00122Q001F0025015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0026012Q00122Q001F0027015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0028012Q00122Q001F0029015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E002A012Q00122Q001F002B015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E002C012Q00123D011F002D013Q0054011D001F000200122Q001E00946Q001C001D001E4Q001D00073Q00122Q001E002E012Q00122Q001F002F015Q001D001F00024Q001E00016Q001C001D001E4Q001D00073Q00122Q001E0030012Q00122Q001F0031015Q001D001F00024Q001E00016Q001C001D001E4Q001D3Q00084Q001E00073Q00122Q001F0032012Q00122Q00200033015Q001E0020000200122Q001F0034012Q00122Q00200035015Q001F001F002000122Q00200036012Q00122Q00210037012Q00122Q00220006015Q001F002200024Q001D001E001F4Q001E00073Q00122Q001F0038012Q00122Q00200039015Q001E0020000200122Q001F0034012Q00122Q00200035015Q001F001F002000122Q00200037012Q00122Q0021003A012Q00122Q0022003B015Q001F002200024Q001D001E001F4Q001E00073Q00122Q001F003C012Q00122Q0020003D015Q001E0020000200122Q001F0034012Q00122Q00200035015Q001F001F002000122Q00200013012Q00122Q0021003E012Q00122Q0022008D6Q001F002200024Q001D001E001F4Q001E00073Q00122Q001F003F012Q00122Q00200040015Q001E0020000200122Q001F0034012Q00122Q00200035015Q001F001F002000122Q0020003B012Q00122Q00210041012Q00122Q00220037015Q001F002200024Q001D001E001F4Q001E00073Q00122Q001F0042012Q00122Q00200043015Q001E0020000200122Q001F0034012Q00122Q00200035015Q001F001F002000122Q00200044012Q00122Q0021008A3Q00122Q0022003B015Q001F002200024Q001D001E001F4Q001E00073Q00122Q001F0045012Q00122Q00200046015Q001E00200002001298011F0034012Q00122Q00200035015Q001F001F002000122Q00200047012Q00122Q00210047012Q00122Q00220048015Q001F002200024Q001D001E001F4Q001E00073Q00122Q001F0049012Q00123D0120004A013Q00A7001E0020000200122Q001F0034012Q00122Q00200035015Q001F001F002000122Q0020004B012Q00122Q0021004C012Q00122Q0022003B015Q001F002200024Q001D001E001F4Q001E00073Q00123D011F004D012Q00123D0120004E013Q0084001E00200002001209001F0034012Q00123D01200035013Q0068001F001F002000123D0120003B012Q00123D0121004F012Q00123D01220050013Q0084001F002200022Q00D2001D001E001F2Q0012001E00054Q00D8001F00073Q00122Q00200051012Q00122Q00210052015Q001F002100024Q002000073Q00122Q00210053012Q00122Q00220054015Q0020002200024Q002100073Q00122Q00220055012Q00123D01230056013Q00700021002300024Q002200073Q00122Q00230057012Q00122Q00240058015Q0022002400024Q002300073Q00122Q00240059012Q00122Q0025005A015Q0023002500024Q002400073Q00123D0125005B012Q00123D0126005C013Q0087012400264Q00F1001E3Q00012Q0012001F00014Q0014012000073Q00122Q0021005D012Q00122Q0022005E015Q0020002200024Q002100073Q00122Q0022005F012Q00122Q00230060015Q002100236Q001F3Q00012Q0012002000064Q006F002100073Q00123D01220061012Q00123D01230062013Q00840021002300022Q006F002200073Q00123D01230063012Q00123D01240064013Q008400220024000200123D01230065012Q00123D01240066012Q00123D01250067012Q00123D01260010013Q006F002700073Q00123D01280068012Q00123D01290069013Q0087012700294Q00F100203Q00012Q0012002100063Q00123D01220010012Q00123D01230018012Q00123D0124006A012Q00123D01250067012Q00123D0126006B012Q00123D01270066013Q006F002800073Q00123D0129006C012Q00123D012A006D013Q00870128002A4Q00F100213Q00012Q0012002200034Q00D8002300073Q00122Q0024006E012Q00122Q0025006F015Q0023002500024Q002400073Q00122Q00250070012Q00122Q00260071015Q0024002600024Q002500073Q00122Q00260072012Q00123D01270073013Q006D0125002700024Q002600073Q00122Q00270074012Q00122Q00280075015Q002600286Q00223Q00012Q0012002300034Q00D8002400073Q00122Q00250076012Q00122Q00260077015Q0024002600024Q002500073Q00122Q00260078012Q00122Q00270079015Q0025002700024Q002600073Q00122Q0027007A012Q00123D0128007B013Q006D0126002800024Q002700073Q00122Q0028007C012Q00122Q0029007D015Q002700296Q00233Q00012Q0012002400024Q00D8002500073Q00122Q0026007E012Q00122Q0027007F015Q0025002700024Q002600073Q00122Q00270080012Q00122Q00280081015Q0026002800024Q002700073Q00122Q00280082012Q00123D01290083013Q0087012700294Q00F100243Q00012Q0012002500014Q0014012600073Q00122Q00270084012Q00122Q00280085015Q0026002800024Q002700073Q00122Q00280086012Q00122Q00290087015Q002700296Q00253Q00012Q0012002600034Q00D8002700073Q00122Q00280088012Q00122Q00290089015Q0027002900024Q002800073Q00122Q0029008A012Q00122Q002A008B015Q0028002A00024Q002900073Q00122Q002A008C012Q00123D012B008D013Q006D0129002B00024Q002A00073Q00122Q002B008E012Q00122Q002C008F015Q002A002C6Q00263Q00012Q00120027000A4Q00AE00283Q00024Q002900073Q00122Q002A0090012Q00122Q002B0091015Q0029002B00024Q002A00073Q00122Q002B0092012Q00122Q002C0093015Q002A002C00024Q00280029002A2Q006F002900073Q00123D012A0094012Q00123D012B0095013Q00840029002B0002001209002A0096012Q001295012B0097015Q002A002A002B00122Q002B0098012Q00122Q002C0099012Q00122Q002D009A015Q002A002D00024Q00280029002A4Q00293Q00024Q002A00073Q00122Q002B009B012Q00122Q002C009C015Q002A002C00024Q002B00073Q00122Q002C009D012Q00122Q002D009E015Q002B002D00024Q0029002A002B4Q002A00073Q00122Q002B009F012Q00122Q002C00A0015Q002A002C000200122Q002B0096012Q00122Q002C0097015Q002B002B002C00122Q002C00A1012Q00122Q002D00A2012Q00122Q002E00A3015Q002B002E00024Q0029002A002B4Q002A3Q00024Q002B00073Q00122Q002C00A4012Q00122Q002D00A5015Q002B002D00024Q002C00073Q00122Q002D00A6012Q00122Q002E00A7015Q002C002E00024Q002A002B002C4Q002B00073Q00122Q002C00A8012Q00122Q002D00A9015Q002B002D000200122Q002C0096012Q00122Q002D0097015Q002C002C002D00122Q002D00AA012Q00122Q002E00AB012Q00122Q002F00AC015Q002C002F00024Q002A002B002C4Q002B3Q00024Q002C00073Q00122Q002D00AD012Q00122Q002E00AE015Q002C002E00024Q002D00073Q00122Q002E00AF012Q00122Q002F00B0015Q002D002F00024Q002B002C002D4Q002C00073Q00122Q002D00B1012Q00122Q002E00B2015Q002C002E000200122Q002D0096012Q00122Q002E0097015Q002D002D002E00122Q002E00B3012Q00122Q002F00B4012Q00122Q003000B5015Q002D003000024Q002B002C002D4Q002C3Q00024Q002D00073Q00122Q002E00B6012Q00122Q002F00B7015Q002D002F00024Q002E00073Q00122Q002F00B8012Q00123F003000B9015Q002E003000024Q002C002D002E4Q002D00073Q00122Q002E00BA012Q00122Q002F00BB015Q002D002F000200122Q002E0096012Q001295012F0097015Q002E002E002F00122Q002F00BC012Q00122Q003000BD012Q00122Q003100BE015Q002E003100024Q002C002D002E4Q002D3Q00024Q002E00073Q00122Q002F00BF012Q00122Q003000C0015Q002E003000024Q002F00073Q00122Q003000C1012Q00122Q003100C2015Q002F003100024Q002D002E002F4Q002E00073Q00122Q002F00C3012Q00122Q003000C4015Q002E0030000200122Q002F0096012Q00122Q00300097015Q002F002F003000122Q003000C5012Q00122Q003100BD012Q00122Q003200C6015Q002F003200024Q002D002E002F4Q002E3Q00024Q002F00073Q00122Q003000C7012Q00122Q003100C8015Q002F003100024Q003000073Q00122Q003100C9012Q00122Q003200CA015Q0030003200024Q002E002F00304Q002F00073Q00122Q003000CB012Q00122Q003100CC015Q002F0031000200122Q00300096012Q00122Q00310097015Q00300030003100122Q003100CD012Q00122Q003200BD012Q00122Q003300CE015Q0030003300024Q002E002F00304Q002F3Q00024Q003000073Q00122Q003100CF012Q00122Q003200D0015Q0030003200024Q003100073Q00122Q003200D1012Q00122Q003300D2015Q0031003300024Q002F003000314Q003000073Q00122Q003100D3012Q00122Q003200D4015Q00300032000200122Q00310096012Q00122Q00320097015Q00310031003200122Q003200D5012Q00122Q003300BD012Q00122Q003400D6015Q0031003400024Q002F003000314Q00303Q00024Q003100073Q00122Q003200D7012Q00122Q003300D8015Q0031003300024Q003200073Q00122Q003300D9012Q00123F003400DA015Q0032003400024Q0030003100324Q003100073Q00122Q003200DB012Q00122Q003300DC015Q00310033000200122Q00320096012Q00123D01330097013Q006800320032003300123D013300DD012Q00123D013400BD012Q00123D013500DE013Q00840032003500022Q00D20030003100322Q00AE00313Q00024Q003200073Q00122Q003300DF012Q00122Q003400E0015Q0032003400024Q003300073Q00122Q003400E1012Q00122Q003500E2015Q0033003500024Q0031003200332Q006F003200073Q00123D013300E3012Q00123D013400E4013Q008400320034000200120900330096012Q00123D01340097013Q006800330033003400123D013400E5012Q00124E003500BD012Q00122Q003600E6015Q0033003600024Q0031003200334Q0027000A00012Q0012002800134Q00B1012900073Q00122Q002A00E7012Q00122Q002B00E8015Q0029002B00024Q002A00073Q00122Q002B00E9012Q00122Q002C00EA015Q002A002C00024Q002B00073Q00122Q002C00EB012Q00122Q002D00EC015Q002B002D00024Q002C00073Q00122Q002D00ED012Q00122Q002E00EE015Q002C002E00024Q002D00073Q00122Q002E00EF012Q00122Q002F00F0015Q002D002F00024Q002E00073Q00122Q002F00F1012Q00122Q003000F2015Q002E003000024Q002F00073Q00122Q003000F3012Q00122Q003100F4015Q002F003100024Q003000073Q00122Q003100F5012Q00122Q003200F6015Q0030003200024Q003100073Q00122Q003200F7012Q00122Q003300F8015Q0031003300024Q003200073Q00122Q003300F9012Q00122Q003400FA015Q0032003400024Q003300073Q00122Q003400FB012Q00122Q003500FC015Q0033003500024Q003400073Q00122Q003500FD012Q00122Q003600FE015Q0034003600024Q003500073Q00122Q003600FF012Q00122Q00372Q00025Q0035003700024Q003600073Q00122Q00370001022Q00122Q0038002Q025Q0036003800024Q003700073Q00122Q00380003022Q00122Q00390004025Q0037003900024Q003800073Q00122Q00390005022Q00122Q003A0006025Q0038003A00024Q003900073Q00122Q003A0007022Q00122Q003B0008025Q0039003B00024Q003A00073Q00122Q003B0009022Q00122Q003C000A025Q003A003C00024Q003B00073Q00122Q003C000B022Q00122Q003D000C025Q003B003D00024Q003C00073Q00122Q003D000D022Q00122Q003E000E025Q003C003E00022Q00D8003D00073Q00122Q003E000F022Q00122Q003F0010025Q003D003F00024Q003E00073Q00122Q003F0011022Q00122Q00400012025Q003E004000024Q003F00073Q00122Q00400013022Q00123D01410014023Q0087013F00414Q00F100283Q00012Q0074012900014Q0012002A5Q00063D002B0007000100012Q006F3Q002A3Q0012C1002C000B3Q00122Q002D0015025Q002C000200024Q002D00073Q00122Q002E0016022Q00122Q002F0017025Q002D002F000200062Q002C00580501002D00049F012Q00580501001209002C000B3Q001209002D0015023Q004C002C000200022Q006F002D00073Q00123D012E0018022Q00123D012F0019023Q0084002D002F000200069F002C00630501002D00049F012Q00630501001209002C000B3Q001209002D0015022Q00123D012E0097013Q0068002D002D002E2Q004C002C000200022Q006F002D00073Q00123D012E001A022Q00123D012F001B023Q0084002D002F00020006CB002C00640501002D00049F012Q006405012Q006D002C6Q0074012C00014Q0012002D5Q00063D002E0008000100022Q006F3Q002C4Q006F3Q002D4Q0012002F3Q00072Q006F003000073Q0012C90031001C022Q00122Q0032001D025Q00300032000200122Q0031001E025Q0031000F00312Q00D2002F003000312Q006F003000073Q0012C90031001F022Q00122Q00320020025Q00300032000200122Q00310021025Q0031000F00312Q00D2002F003000312Q006F003000073Q0012C900310022022Q00122Q00320023025Q00300032000200122Q00310024025Q0031000F00312Q00D2002F003000312Q006F003000073Q0012C900310025022Q00122Q00320026025Q00300032000200122Q00310027025Q0031000F00312Q00D2002F003000312Q006F003000073Q0012C900310028022Q00122Q00320029025Q00300032000200122Q0031002A025Q0031000F00312Q00D2002F003000312Q006F003000073Q0012C90031002B022Q00122Q0032002C025Q00300032000200122Q0031002D025Q0031000F00312Q00D2002F003000312Q006F003000073Q00122E0131002E022Q00122Q0032002F025Q00300032000200122Q00310030025Q0031000F00314Q002F0030003100122Q00300031025Q0030000E003000062Q003000A505013Q00049F012Q00A5050100123D01300031023Q00680030000E003000123D01310032023Q00680030003000310006EF003000A60501000100049F012Q00A6050100123D0130004B012Q00120900310033022Q00124D01320097015Q0031003100324Q003200073Q00122Q00330034022Q00122Q00340035025Q003200346Q00313Q000200122Q00320036025Q003300073Q00122Q00340037022Q00123D01350038023Q00D30033003500024Q00310032003300122Q00320039025Q0033001B6Q0033000100024Q0031003200334Q00328Q00338Q00348Q003500373Q00123D013800154Q007401396Q0074013A6Q0074013B6Q0074013C5Q00123D013D00153Q00123D013E00153Q00123D013F00153Q00123D014000153Q00123D014100153Q00063D00420009000100022Q006F3Q00074Q006F3Q000D3Q00063D0043000A000100032Q006F3Q00134Q006F3Q00194Q006F3Q00073Q00063D0044000B000100012Q006F3Q00073Q00063D0045000C000100012Q006F3Q00073Q00063D0046000D000100012Q006F3Q00073Q00063D0047000E000100012Q006F3Q00073Q00063D0048000F000100012Q006F3Q00073Q00063D00490010000100012Q006F3Q00073Q00063D004A0011000100022Q006F3Q00114Q006F3Q00073Q00063D004B0012000100012Q006F3Q004A3Q00063D004C0013000100042Q006F3Q000A4Q006F3Q00134Q006F3Q00074Q006F3Q00333Q00063D004D0014000100022Q006F3Q00334Q006F3Q00073Q001203014E003A022Q00122Q004F0097015Q004E004E004F4Q004E0001000200122Q004F003B022Q00122Q005000493Q00122Q0051003C025Q00500050005100122Q0051003D025Q0050005000512Q00D2004E004F005000123D014F003E023Q0074015000014Q00D2004E004F005000063D004F0015000100042Q006F3Q00134Q006F3Q000E4Q006F3Q00074Q006F3Q004E3Q00063D00500016000100022Q006F3Q00074Q006F3Q000E3Q00063D00510017000100032Q006F3Q00074Q006F3Q004D4Q006F3Q004B3Q00063D005200180001000A2Q006F3Q00134Q006F3Q000E4Q006F3Q00074Q006F3Q00444Q006F3Q00454Q006F3Q00474Q006F3Q00434Q006F3Q000D4Q006F3Q00504Q006F3Q004F3Q00063D00530019000100022Q006F3Q00524Q006F3Q000A3Q00063D0054001A000100042Q006F3Q00294Q006F3Q001C4Q006F3Q00534Q006F3Q00514Q007401556Q0042005600593Q00123D015A00154Q0074015B00013Q00063D005C001B000100042Q006F3Q005A4Q006F3Q005B4Q006F3Q001C4Q006F3Q00543Q00063D005D001C0001000E2Q006F3Q00554Q006F3Q00074Q006F3Q001A4Q006F3Q00564Q006F3Q00294Q006F3Q001C4Q006F3Q00544Q006F3Q00184Q006F3Q00574Q006F3Q00164Q006F3Q005C4Q006F3Q00584Q006F3Q00144Q006F3Q00593Q00063D005E001D000100082Q006F3Q00554Q006F3Q00074Q006F3Q00564Q006F3Q001A4Q006F3Q00574Q006F3Q00184Q006F3Q00584Q006F3Q00594Q0078005F005D6Q005F000100014Q005F002E6Q006000073Q00122Q0061003F022Q00122Q00620040025Q006000626Q005F3Q00024Q0060002E6Q006100073Q00123D01620041022Q00121001630042025Q006100636Q00603Q00024Q0061002E6Q006200073Q00122Q00630043022Q00122Q00640044025Q006200646Q00613Q00024Q0062002E4Q006F006300073Q00123700640045022Q00122Q00650046025Q006300656Q00623Q000200062Q005F005906013Q00049F012Q0059060100123D01630047022Q0012E300640048025Q005F0063006400122Q00630049022Q00122Q0064004A025Q005F0063006400122Q0063004B025Q00648Q005F006300640006FA0060006406013Q00049F012Q0064060100123D01630047022Q0012E300640048025Q00600063006400122Q00630049022Q00122Q0064004A025Q00600063006400122Q0063004B025Q00648Q0060006300640006FA0061006906013Q00049F012Q0069060100123D01630047022Q00123D01640048023Q00D20061006300640006FA0062007706013Q00049F012Q0077060100123D01630047022Q00123D0164004C023Q00D200620063006400123D01630049022Q0012E30064004D025Q00620063006400122Q0063004E022Q00122Q0064004F025Q00620063006400122Q0063004B025Q006400016Q00620063006400063D0063001E000100012Q006F3Q00343Q0002A90164001F3Q00063D00650020000100032Q006F3Q00344Q006F3Q00074Q006F3Q002E3Q00063D00660021000100012Q006F3Q00323Q00063D00670022000100092Q006F3Q001C4Q006F3Q000E4Q006F3Q00664Q006F3Q00074Q006F3Q00324Q006F3Q00314Q006F3Q001D4Q006F3Q00444Q006F3Q00434Q001200685Q00063D00690023000100012Q006F3Q00683Q00063D006A0024000100022Q006F3Q000E4Q006F3Q00073Q00063D006B00250001000A2Q006F3Q00134Q006F3Q00074Q006F3Q001C4Q006F3Q003A4Q006F3Q000E4Q006F3Q000D4Q006F3Q006A4Q006F3Q00364Q006F3Q00384Q006F3Q00393Q001289006E0050025Q006C0015006E4Q006E00073Q00122Q006F0051022Q00122Q00700052025Q006E0070000200122Q006F0053025Q006C006F000200122Q006F0050025Q006D0015006F4Q006F00073Q00122Q00700054022Q00122Q00710055025Q006F0071000200122Q00700010015Q006D0070000200122Q00700050025Q006E001500704Q007000073Q00122Q00710056022Q00122Q00720057025Q00700072000200122Q00710058025Q006E0071000200122Q00710050025Q006F001500714Q007100073Q00122Q00720059022Q00122Q0073005A025Q00710073000200122Q00720067015Q006F0072000200122Q0072005B025Q0070001500724Q0072006C6Q00733Q00064Q007400073Q00122Q0075005C022Q00122Q0076005D025Q0074007600024Q007500073Q00122Q0076005E022Q00122Q0077005F025Q0075007700024Q0073007400754Q007400073Q00122Q00750060022Q00122Q00760061025Q0074007600024Q007500073Q00122Q00760062022Q00122Q00770063025Q0075007700024Q0073007400754Q007400073Q00122Q00750064022Q00122Q00760065025Q0074007600024Q007500016Q0073007400754Q007400073Q00122Q00750066022Q00122Q00760067025Q00740076000200122Q00750068025Q0075001C00754Q0073007400754Q007400073Q00122Q00750069022Q00122Q0076006A025Q00740076000200063D00750026000100022Q006F3Q001C4Q006F3Q00354Q00EE0073007400754Q007400073Q00122Q0075006B022Q00122Q0076006C025Q0074007600024Q007500016Q0073007400754Q00700073000200122Q0073006D025Q0071007000732Q006F007300073Q00123D0174006E022Q00123D0175006F023Q00840073007500022Q006F0074001F3Q00123D0175004C022Q00063D00760027000100012Q006F3Q001C4Q00DB00710076000100122Q0073006D025Q0071007000734Q007300073Q00122Q00740070022Q00122Q00750071025Q0073007500024Q007400203Q00122Q0075004C022Q00063D00760028000100012Q006F3Q001C4Q00DB00710076000100122Q0073006D025Q0071007000734Q007300073Q00122Q00740072022Q00122Q00750073025Q0073007500024Q007400223Q00122Q0075004C022Q00063D00760029000100012Q006F3Q001C4Q00DB00710076000100122Q0073006D025Q0071007000734Q007300073Q00122Q00740074022Q00122Q00750075025Q0073007500024Q007400233Q00122Q00750076022Q00063D0076002A000100012Q006F3Q001C4Q003400710076000100122Q00730077025Q0071007000734Q007300073Q00122Q00740078022Q00122Q00750079025Q00730075000200122Q0074007A025Q0074001C007400063D0075002B000100012Q006F3Q001C4Q002201710075000100122Q0073007B025Q0071007000734Q007300073Q00122Q0074007C022Q00122Q0075007D025Q00730075000200122Q0074007E022Q00122Q0075007F022Q00122Q00760080023Q00680076001C007600063D0077002C000100012Q006F3Q001C4Q002201710077000100122Q0073007B025Q0071007000734Q007300073Q00122Q00740081022Q00122Q00750082025Q00730075000200122Q0074004C022Q00122Q00750083022Q00122Q00760084023Q00680076001C007600063D0077002D000100012Q006F3Q001C4Q002201710077000100122Q0073007B025Q0071007000734Q007300073Q00122Q00740085022Q00122Q00750086025Q00730075000200122Q0074008A3Q00122Q00750087022Q00122Q00760088023Q00680076001C007600063D0077002E000100012Q006F3Q001C4Q003400710077000100122Q00730077025Q0071007000734Q007300073Q00122Q00740089022Q00122Q0075008A025Q00730075000200122Q0074008B025Q0074001C007400063D0075002F000100012Q006F3Q001C4Q003400710075000100122Q00730077025Q0071007000734Q007300073Q00122Q0074008C022Q00122Q0075008D025Q00730075000200122Q0074008E025Q0074001C007400063D00750030000100012Q006F3Q001C4Q003400710075000100122Q00730077025Q0071007000734Q007300073Q00122Q0074008F022Q00122Q00750090025Q00730075000200122Q00740091025Q0074001C007400063D00750031000100012Q006F3Q001C4Q003400710075000100122Q00730077025Q0071007000734Q007300073Q00122Q00740092022Q00122Q00750093025Q00730075000200122Q00740094025Q0074001C007400063D00750032000100012Q006F3Q001C4Q003400710075000100122Q00730077025Q0071007000734Q007300073Q00122Q00740095022Q00122Q00750096025Q00730075000200122Q00740097025Q0074001C007400063D00750033000100012Q006F3Q001C4Q002201710075000100122Q0073007B025Q0071007000734Q007300073Q00122Q00740098022Q00122Q00750099025Q00730075000200122Q0074004F022Q00122Q00750083022Q00122Q0076009A023Q00680076001C007600063D00770034000100012Q006F3Q001C4Q002201710077000100122Q0073007B025Q0071007000734Q007300073Q00122Q0074009B022Q00122Q0075009C025Q00730075000200122Q0074004C022Q00122Q0075007E022Q00122Q0076009D023Q00680076001C007600063D00770035000100012Q006F3Q001C4Q00F800710077000100122Q0073005B025Q0071001500734Q0073006C6Q00743Q00044Q007500073Q00122Q0076009E022Q00122Q0077009F025Q0075007700024Q007600073Q00123D017700A0022Q001202007800A1025Q0076007800024Q0074007500764Q007500073Q00122Q007600A2022Q00122Q007700A3025Q0075007700024Q007600073Q00122Q007700A4022Q00122Q007800A5023Q00840076007800022Q00980074007500764Q007500073Q00122Q007600A6022Q00122Q007700A7025Q0075007700024Q00768Q0074007500764Q007500073Q00122Q007600A8022Q00122Q007700A9023Q00840075007700022Q005C007600016Q0074007500764Q00710074000200122Q00740077025Q0072007100744Q007400073Q00122Q007500AA022Q00122Q007600AB025Q00740076000200122Q007500AC023Q00680075001C007500063D00760036000100012Q006F3Q001C4Q003400720076000100122Q00740077025Q0072007100744Q007400073Q00122Q007500AD022Q00122Q007600AE025Q00740076000200122Q007500AF025Q0075001C007500063D00760037000100012Q006F3Q001C4Q002201720076000100122Q0074007B025Q0072007100744Q007400073Q00122Q007500B0022Q00122Q007600B1025Q00740076000200122Q00750050012Q00122Q007600733Q00122Q007700B2023Q00680077001C007700063D00780038000100012Q006F3Q001C4Q002201720078000100122Q0074007B025Q0072007100744Q007400073Q00122Q007500B3022Q00122Q007600B4025Q00740076000200122Q007500153Q00122Q007600B5022Q00122Q007700B6023Q00680077001C007700063D00780039000100012Q006F3Q001C4Q00DB00720078000100122Q0074006D025Q0072007100744Q007400073Q00122Q007500B7022Q00122Q007600B8025Q0074007600024Q007500243Q00122Q0076004C022Q00063D0077003A000100012Q006F3Q001C4Q002201720077000100122Q0074007B025Q0072007100744Q007400073Q00122Q007500B9022Q00122Q007600BA025Q00740076000200122Q007500BB022Q00122Q007600BC022Q00122Q007700BD023Q00680077001C007700063D0078003B000100012Q006F3Q001C4Q00F800720078000100122Q0074005B025Q0072001500744Q0074006C6Q00753Q00064Q007600073Q00122Q007700BE022Q00122Q007800BF025Q0076007800024Q007700073Q00123D017800C0022Q001202007900C1025Q0077007900024Q0075007600774Q007600073Q00122Q007700C2022Q00122Q007800C3025Q0076007800024Q007700073Q00122Q007800C4022Q00122Q007900C5023Q00840077007900022Q00980075007600774Q007600073Q00122Q007700C6022Q00122Q007800C7025Q0076007800024Q007700016Q0075007600774Q007600073Q00122Q007700C8022Q00122Q007800C9023Q0084007600780002001231007700CA025Q0077001C00774Q0075007600774Q007600073Q00122Q007700CB022Q00122Q007800CC025Q00760078000200063D0077003C000100012Q006F3Q001C4Q00EE0075007600774Q007600073Q00122Q007700CD022Q00122Q007800CE025Q0076007800024Q007700016Q0075007600774Q00720075000200122Q0075007B025Q0073007200752Q006F007500073Q00129E007600CF022Q00122Q007700D0025Q00750077000200122Q0076007E022Q00122Q0077007F022Q00122Q007800D1025Q0078001C007800063D0079003D000100012Q006F3Q001C4Q00DB00730079000100122Q0075006D025Q0073007200754Q007500073Q00122Q007600D2022Q00122Q007700D3025Q0075007700024Q007600223Q00122Q0077004C022Q00063D0078003E000100012Q006F3Q001C4Q002201730078000100122Q0075007B025Q0073007200754Q007500073Q00122Q007600D4022Q00122Q007700D5025Q00750077000200122Q0076004C022Q00122Q0077008A3Q00122Q007800D6023Q00680078001C007800063D0079003F000100012Q006F3Q001C4Q003400730079000100122Q00750077025Q0073007200754Q007500073Q00122Q007600D7022Q00122Q007700D8025Q00750077000200122Q007600D9025Q0076001C007600063D00770040000100012Q006F3Q001C4Q003400730077000100122Q00750077025Q0073007200754Q007500073Q00122Q007600DA022Q00122Q007700DB025Q00750077000200122Q007600DC025Q0076001C007600063D00770041000100012Q006F3Q001C4Q003400730077000100122Q00750077025Q0073007200754Q007500073Q00122Q007600DD022Q00122Q007700DE025Q00750077000200122Q007600DF025Q0076001C007600063D00770042000100012Q006F3Q001C4Q003400730077000100122Q00750077025Q0073007200754Q007500073Q00122Q007600E0022Q00122Q007700E1025Q00750077000200122Q007600E2025Q0076001C007600063D00770043000100012Q006F3Q001C4Q003400730077000100122Q00750077025Q0073007200754Q007500073Q00122Q007600E3022Q00122Q007700E4025Q00750077000200122Q007600E5025Q0076001C007600063D00770044000100012Q006F3Q001C4Q00DB00730077000100122Q0075006D025Q0073007200754Q007500073Q00122Q007600E6022Q00122Q007700E7025Q0075007700024Q007600203Q00122Q00770076022Q00063D00780045000100012Q006F3Q001C4Q002201730078000100122Q0075007B025Q0073007200754Q007500073Q00122Q007600E8022Q00122Q007700E9025Q00750077000200122Q007600153Q00122Q00770048012Q00122Q007800EA023Q00680078001C007800063D00790046000100012Q006F3Q001C4Q003400730079000100122Q00750077025Q0073007200754Q007500073Q00122Q007600EB022Q00122Q007700EC025Q00750077000200122Q007600ED025Q0076001C007600063D00770047000100012Q006F3Q001C4Q00F800730077000100122Q0075005B025Q0073001500754Q0075006D6Q00763Q00064Q007700073Q00122Q007800EE022Q00122Q007900EF025Q0077007900024Q007800073Q00123D017900F0022Q001202007A00F1025Q0078007A00024Q0076007700784Q007700073Q00122Q007800F2022Q00122Q007900F3025Q0077007900024Q007800073Q00122Q007900F4022Q00122Q007A00F5023Q00840078007A00022Q00980076007700784Q007700073Q00122Q007800F6022Q00122Q007900F7025Q0077007900024Q007800016Q0076007700784Q007700073Q00122Q007800F8022Q00122Q007900F9023Q0084007700790002001231007800FA025Q0078001C00784Q0076007700784Q007700073Q00122Q007800FB022Q00122Q007900FC025Q00770079000200063D00780048000100012Q006F3Q001C4Q00EE0076007700784Q007700073Q00122Q007800FD022Q00122Q007900FE025Q0077007900024Q007800016Q0076007700784Q00730076000200122Q0076006D025Q0074007300762Q006F007600073Q00123D017700FF022Q00123D01782Q00033Q00840076007800022Q006F007700253Q00123D0178004C022Q00063D00790049000100012Q006F3Q001C4Q00DB00740079000100122Q0076006D025Q0074007300764Q007600073Q00122Q00770001032Q00122Q00780002035Q0076007800024Q007700263Q00122Q0078004C022Q00063D0079004A000100012Q006F3Q001C4Q00DB00740079000100122Q0076006D025Q0074007300764Q007600073Q00122Q0077002Q032Q00122Q00780004035Q0076007800024Q0077001E3Q00122Q0078004C022Q00063D0079004B000100012Q006F3Q001C4Q00DB00740079000100122Q0076006D025Q0074007300764Q007600073Q00122Q00770005032Q00122Q00780006035Q0076007800024Q0077001E3Q00122Q0078009C3Q00063D0079004C000100012Q006F3Q001C4Q002201740079000100122Q0076007B025Q0074007300764Q007600073Q00122Q00770007032Q00122Q00780008035Q00760078000200122Q007700153Q00122Q0078008A3Q00122Q00790009033Q00680079001C007900063D007A004D000100012Q006F3Q001C4Q00220174007A000100122Q0076007B025Q0074007300764Q007600073Q00122Q0077000A032Q00122Q0078000B035Q00760078000200122Q007700153Q00122Q0078008A3Q00122Q0079000C033Q00680079001C007900063D007A004E000100012Q006F3Q001C4Q00340074007A000100122Q00760077025Q0074007300764Q007600073Q00122Q0077000D032Q00122Q0078000E035Q00760078000200122Q0077000F035Q0077001C007700063D0078004F000100012Q006F3Q001C4Q00F800740078000100122Q0076005B025Q0074001500764Q0076006D6Q00773Q00064Q007800073Q00122Q00790010032Q00122Q007A0011035Q0078007A00024Q007900073Q00123D017A0012032Q001202007B0013035Q0079007B00024Q0077007800794Q007800073Q00122Q00790014032Q00122Q007A0015035Q0078007A00024Q007900073Q00122Q007A0016032Q00122Q007B0017033Q00840079007B00022Q00980077007800794Q007800073Q00122Q00790018032Q00122Q007A0019035Q0078007A00024Q007900016Q0077007800794Q007800073Q00122Q0079001A032Q00122Q007A001B033Q00840078007A00020012310079001C035Q0079001C00794Q0077007800794Q007800073Q00122Q0079001D032Q00122Q007A001E035Q0078007A000200063D00790050000100012Q006F3Q001C4Q00EE0077007800794Q007800073Q00122Q0079001F032Q00122Q007A0020035Q0078007A00024Q007900016Q0077007800794Q00740077000200122Q00770077025Q0075007400772Q006F007700073Q0012C900780021032Q00122Q00790022035Q00770079000200122Q00780023035Q0078001C007800063D00790051000100012Q006F3Q001C4Q003400750079000100122Q00770077025Q0075007400774Q007700073Q00122Q00780024032Q00122Q00790025035Q00770079000200122Q00780026035Q0078001C007800063D00790052000100012Q006F3Q001C4Q003400750079000100122Q00770077025Q0075007400774Q007700073Q00122Q00780027032Q00122Q00790028035Q00770079000200122Q00780029035Q0078001C007800063D00790053000100012Q006F3Q001C4Q003400750079000100122Q00770077025Q0075007400774Q007700073Q00122Q0078002A032Q00122Q0079002B035Q00770079000200122Q0078002C035Q0078001C007800063D00790054000100012Q006F3Q001C4Q003400750079000100122Q00770077025Q0075007400774Q007700073Q00122Q0078002D032Q00122Q0079002E035Q00770079000200122Q0078002F035Q0078001C007800063D00790055000100012Q006F3Q001C4Q003400750079000100122Q00770077025Q0075007400774Q007700073Q00122Q00780030032Q00122Q00790031035Q00770079000200122Q00780032035Q0078001C007800063D00790056000100012Q006F3Q001C4Q003400750079000100122Q00770077025Q0075007400774Q007700073Q00122Q00780033032Q00122Q00790034035Q00770079000200122Q00780035035Q0078001C007800063D00790057000100012Q006F3Q001C4Q003400750079000100122Q00770077025Q0075007400774Q007700073Q00122Q00780036032Q00122Q00790037035Q00770079000200122Q00780038035Q0078001C007800063D00790058000100012Q006F3Q001C4Q003400750079000100122Q00770077025Q0075007400774Q007700073Q00122Q00780039032Q00122Q0079003A035Q00770079000200122Q0078003B035Q0078001C007800063D00790059000100012Q006F3Q001C4Q002201750079000100122Q0077007B025Q0075007400774Q007700073Q00122Q0078003C032Q00122Q0079003D035Q00770079000200122Q0078003E032Q00122Q00790087022Q00122Q007A003F033Q0068007A001C007A00063D007B005A000100012Q006F3Q001C4Q00340075007B000100122Q00770077025Q0075007400774Q007700073Q00122Q00780040032Q00122Q00790041035Q00770079000200122Q00780042035Q0078001C007800063D0079005B000100012Q006F3Q001C4Q00F800750079000100122Q0077005B025Q0075001500774Q0077006D6Q00783Q00044Q007900073Q00122Q007A0043032Q00122Q007B0044035Q0079007B00024Q007A00073Q00123D017B0045032Q001202007C0046035Q007A007C00024Q00780079007A4Q007900073Q00122Q007A0047032Q00122Q007B0048035Q0079007B00024Q007A00073Q00122Q007B0049032Q00122Q007C004A033Q0084007A007C00022Q009800780079007A4Q007900073Q00122Q007A004B032Q00122Q007B004C035Q0079007B00024Q007A8Q00780079007A4Q007900073Q00122Q007A004D032Q00122Q007B004E033Q00840079007B00022Q005C007A00016Q00780079007A4Q00750078000200122Q00780077025Q0076007500784Q007800073Q00122Q0079004F032Q00122Q007A0050035Q0078007A000200122Q00790051033Q00680079001C007900063D007A005C000100012Q006F3Q001C4Q00340076007A000100122Q00780077025Q0076007500784Q007800073Q00122Q00790052032Q00122Q007A0053035Q0078007A000200122Q00790054035Q0079001C007900063D007A005D000100012Q006F3Q001C4Q00340076007A000100122Q00780077025Q0076007500784Q007800073Q00122Q00790055032Q00122Q007A0056035Q0078007A000200122Q00790057035Q0079001C007900063D007A005E000100012Q006F3Q001C4Q00340076007A000100122Q00780077025Q0076007500784Q007800073Q00122Q00790058032Q00122Q007A0059035Q0078007A000200122Q0079005A035Q0079001C007900063D007A005F000100012Q006F3Q001C4Q00DB0076007A000100122Q0078006D025Q0076007500784Q007800073Q00122Q0079005B032Q00122Q007A005C035Q0078007A00024Q0079001E3Q00122Q007A004C022Q00063D007B0060000100012Q006F3Q001C4Q00340076007B000100122Q00780077025Q0076007500784Q007800073Q00122Q0079005D032Q00122Q007A005E035Q0078007A000200122Q0079005F035Q0079001C007900063D007A0061000100012Q006F3Q001C4Q00340076007A000100122Q00780077025Q0076007500784Q007800073Q00122Q00790060032Q00122Q007A0061035Q0078007A000200122Q00790062035Q0079001C007900063D007A0062000100012Q006F3Q001C4Q00340076007A000100122Q00780077025Q0076007500784Q007800073Q00122Q00790063032Q00122Q007A0064035Q0078007A000200122Q00790065035Q0079001C007900063D007A0063000100012Q006F3Q001C4Q00340076007A000100122Q00780077025Q0076007500784Q007800073Q00122Q00790066032Q00122Q007A0067035Q0078007A000200122Q00790068035Q0079001C007900063D007A0064000100012Q006F3Q001C4Q00220176007A000100122Q0078007B025Q0076007500784Q007800073Q00122Q00790069032Q00122Q007A006A035Q0078007A000200122Q0079004B012Q00122Q007A006B032Q00122Q007B006C033Q0068007B001C007B00063D007C0065000100012Q006F3Q001C4Q00F80076007C000100122Q0078005B025Q0076001500784Q0078006E6Q00793Q00044Q007A00073Q00122Q007B006D032Q00122Q007C006E035Q007A007C00024Q007B00073Q00123D017C006F032Q001202007D0070035Q007B007D00024Q0079007A007B4Q007A00073Q00122Q007B0071032Q00122Q007C0072035Q007A007C00024Q007B00073Q00122Q007C0073032Q00122Q007D0074033Q0084007B007D00022Q00980079007A007B4Q007A00073Q00122Q007B0075032Q00122Q007C0076035Q007A007C00024Q007B8Q0079007A007B4Q007A00073Q00122Q007B0077032Q00122Q007C0078033Q0084007A007C00022Q005C007B00016Q0079007A007B4Q00760079000200122Q00790077025Q0077007600794Q007900073Q00122Q007A0079032Q00122Q007B007A035Q0079007B000200122Q007A007B033Q0068007A001C007A00063D007B0066000100012Q006F3Q001C4Q00220177007B000100122Q0079007B025Q0077007600794Q007900073Q00122Q007A007C032Q00122Q007B007D035Q0079007B000200122Q007A007E032Q00122Q007B007F032Q00122Q007C0080033Q0068007C001C007C00063D007D0067000100012Q006F3Q001C4Q00340077007D000100122Q00790077025Q0077007600794Q007900073Q00122Q007A0081032Q00122Q007B0082035Q0079007B000200122Q007A0083035Q007A001C007A00063D007B0068000100022Q006F3Q001C4Q006F3Q00394Q00DB0077007B000100122Q0079006D025Q0077007600794Q007900073Q00122Q007A0084032Q00122Q007B0085035Q0079007B00024Q007A00213Q00122Q007B004C022Q00063D007C0069000100012Q006F3Q001C4Q00220177007C000100122Q0079007B025Q0077007600794Q007900073Q00122Q007A0086032Q00122Q007B0087035Q0079007B000200122Q007A0088032Q00122Q007B0089032Q00122Q007C008A033Q0068007C001C007C00063D007D006A000100012Q006F3Q001C4Q00340077007D000100122Q00790077025Q0077007600794Q007900073Q00122Q007A008B032Q00122Q007B008C035Q0079007B000200122Q007A008D035Q007A001C007A00063D007B006B000100012Q006F3Q001C4Q00340077007B000100122Q00790077025Q0077007600794Q007900073Q00122Q007A008E032Q00122Q007B008F035Q0079007B000200122Q007A0090035Q007A001C007A00063D007B006C000100012Q006F3Q001C4Q00340077007B000100122Q00790077025Q0077007600794Q007900073Q00122Q007A0091032Q00122Q007B0092035Q0079007B000200122Q007A0093035Q007A001C007A00063D007B006D000100012Q006F3Q001C4Q00F80077007B000100122Q0079005B025Q0077001500794Q0079006E6Q007A3Q00044Q007B00073Q00122Q007C0094032Q00122Q007D0095035Q007B007D00024Q007C00073Q00123D017D0096032Q001202007E0097035Q007C007E00024Q007A007B007C4Q007B00073Q00122Q007C0098032Q00122Q007D0099035Q007B007D00024Q007C00073Q00122Q007D009A032Q00122Q007E009B033Q0084007C007E00022Q0098007A007B007C4Q007B00073Q00122Q007C009C032Q00122Q007D009D035Q007B007D00024Q007C8Q007A007B007C4Q007B00073Q00122Q007C009E032Q00122Q007D009F033Q0084007B007D00022Q005C007C00016Q007A007B007C4Q0077007A000200122Q007A0077025Q00780077007A4Q007A00073Q00122Q007B00A0032Q00122Q007C00A1035Q007A007C000200122Q007B00A2033Q0068007B001C007B00063D007C006E000100022Q006F3Q001C4Q006F3Q003A4Q00DB0078007C000100122Q007A006D025Q00780077007A4Q007A00073Q00122Q007B00A3032Q00122Q007C00A4035Q007A007C00024Q007B00213Q00122Q007C0076022Q00063D007D006F000100012Q006F3Q001C4Q00220178007D000100122Q007A007B025Q00780077007A4Q007A00073Q00122Q007B00A5032Q00122Q007C00A6035Q007A007C000200122Q007B007E022Q00122Q007C003E012Q00122Q007D00A7033Q0068007D001C007D00063D007E0070000100012Q006F3Q001C4Q00340078007E000100122Q007A0077025Q00780077007A4Q007A00073Q00122Q007B00A8032Q00122Q007C00A9035Q007A007C000200122Q007B00AA035Q007B001C007B00063D007C0071000100022Q006F3Q001C4Q006F3Q00694Q00F80078007C000100122Q007A005B025Q00780015007A4Q007A006F6Q007B3Q00044Q007C00073Q00122Q007D00AB032Q00122Q007E00AC035Q007C007E00024Q007D00073Q00123D017E00AD032Q001202007F00AE035Q007D007F00024Q007B007C007D4Q007C00073Q00122Q007D00AF032Q00122Q007E00B0035Q007C007E00024Q007D00073Q00122Q007E00B1032Q00122Q007F00B2033Q0084007D007F00022Q0098007B007C007D4Q007C00073Q00122Q007D00B3032Q00122Q007E00B4035Q007C007E00024Q007D8Q007B007C007D4Q007C00073Q00122Q007D00B5032Q00122Q007E00B6033Q0084007C007E00022Q005C007D00016Q007B007C007D4Q0078007B000200122Q007B0077025Q00790078007B4Q007B00073Q00122Q007C00B7032Q00122Q007D00B8035Q007B007D000200122Q007C00B9033Q0068007C001C007C00063D007D0072000100012Q006F3Q001C4Q00340079007D000100122Q007B0077025Q00790078007B4Q007B00073Q00122Q007C00BA032Q00122Q007D00BB035Q007B007D000200122Q007C00BC035Q007C001C007C00063D007D0073000100012Q006F3Q001C4Q00340079007D000100122Q007B0077025Q00790078007B4Q007B00073Q00122Q007C00BD032Q00122Q007D00BE035Q007B007D000200122Q007C00BF035Q007C001C007C00063D007D0074000100012Q006F3Q001C4Q00340079007D000100122Q007B0077025Q00790078007B4Q007B00073Q00122Q007C00C0032Q00122Q007D00C1035Q007B007D000200122Q007C00C2035Q007C001C007C00063D007D0075000100012Q006F3Q001C4Q00220179007D000100122Q007B007B025Q00790078007B4Q007B00073Q00122Q007C00C3032Q00122Q007D00C4035Q007B007D000200122Q007C004F022Q00122Q007D00C5032Q00122Q007E00C6033Q0068007E001C007E00063D007F0076000100012Q006F3Q001C4Q00340079007F000100122Q007B0077025Q00790078007B4Q007B00073Q00122Q007C00C7032Q00122Q007D00C8035Q007B007D000200122Q007C00C9035Q007C001C007C00063D007D0077000100012Q006F3Q001C4Q00340079007D000100122Q007B0077025Q00790078007B4Q007B00073Q00122Q007C00CA032Q00122Q007D00CB035Q007B007D000200122Q007C00CC035Q007C001C007C00063D007D0078000100012Q006F3Q001C4Q001E0079007D000100123D0179004C023Q0012007A5Q001209007B00CD033Q006F007C00274Q0096017B0002007D00049F012Q00C60B0100123D01800036023Q00680080007F00802Q00D2007A007E0080000653007B00C30B01000200049F012Q00C30B0100123D017B004C022Q00128F017E005B025Q007C0015007E4Q007E006F6Q007F3Q00044Q008000073Q00122Q008100CE032Q00122Q008200CF035Q0080008200024Q008100073Q00122Q008200D0032Q001202008300D1035Q0081008300024Q007F008000814Q008000073Q00122Q008100D2032Q00122Q008200D3035Q0080008200024Q008100073Q00122Q008200D4032Q00122Q008300D5033Q00840081008300022Q0098007F008000814Q008000073Q00122Q008100D6032Q00122Q008200D7035Q0080008200024Q00818Q007F008000814Q008000073Q00122Q008100D8032Q00122Q008200D9033Q00840080008200022Q0074018100014Q007C007F008000814Q007C007F000200122Q007F006D025Q007D007C007F4Q007F00073Q00122Q008000DA032Q00122Q008100DB035Q007F008100024Q0080007A3Q00122Q0081004C022Q00063D00820079000100012Q006F3Q00794Q00DB007D0082000100122Q007F00DC035Q007D007C007F4Q007F00073Q00122Q008000DD032Q00122Q008100DE035Q007F008100024Q008000073Q00122Q008100DF032Q00123D018200E0033Q008400800082000200063D0081007A000100042Q006F3Q00274Q006F3Q00794Q006F3Q00134Q006F3Q00074Q00DB007D0081000100122Q007F006D025Q007D007C007F4Q007F00073Q00122Q008000E1032Q00122Q008100E2035Q007F008100024Q008000283Q00122Q0081004C022Q00063D0082007B000100012Q006F3Q007B4Q00DB007D0082000100122Q007F00DC035Q007D007C007F4Q007F00073Q00122Q008000E3032Q00122Q008100E4035Q007F008100024Q008000073Q00122Q008100E5032Q00123D018200E6033Q008400800082000200063D0081007C000100052Q006F3Q00284Q006F3Q007B4Q006F3Q000E4Q006F3Q00074Q006F3Q00134Q00F8007D0081000100122Q007F005B025Q007D0015007F4Q007F006F6Q00803Q00044Q008100073Q00122Q008200E7032Q00122Q008300E8035Q0081008300024Q008200073Q00123D018300E9032Q001202008400EA035Q0082008400024Q0080008100824Q008100073Q00122Q008200EB032Q00122Q008300EC035Q0081008300024Q008200073Q00122Q008300ED032Q00122Q008400EE033Q00840082008400022Q00980080008100824Q008100073Q00122Q008200EF032Q00122Q008300F0035Q0081008300024Q00828Q0080008100824Q008100073Q00122Q008200F1032Q00122Q008300F2033Q00840081008300022Q0074018200014Q00D20080008100822Q0084007D0080000200063D007E007D000100042Q006F3Q00074Q006F3Q00094Q006F3Q00104Q006F3Q001C3Q00063D007F007E000100042Q006F3Q00074Q006F3Q00094Q006F3Q00104Q006F3Q001C3Q00123D018200DC033Q00640180007D00822Q006F008200073Q00123D018300F3032Q00123D018400F4033Q00840082008400022Q006F008300073Q00123D018400F5032Q00123D018500F6033Q00840083008500022Q006F0084007E4Q00DB00800084000100122Q008200DC035Q0080007D00824Q008200073Q00122Q008300F7032Q00122Q008400F8035Q0082008400024Q008300073Q00122Q008400F9032Q00123D018500FA033Q00840083008500022Q006F0084007F4Q00EC0080008400014Q0080002B3Q00122Q008100FB035Q0081000D008100122Q008300FC035Q00810081008300063D0083007F000100072Q006F3Q00294Q006F3Q001C4Q006F3Q00134Q006F3Q00074Q006F3Q00414Q006F3Q003A4Q006F3Q00394Q00D0008100836Q00803Q00014Q0080002B3Q00122Q008100FD035Q00810013008100122Q008300FC035Q00810081008300063D00830080000100032Q006F3Q00294Q006F3Q001C4Q006F3Q00124Q00D0008100836Q00803Q00014Q0080002B3Q00122Q008100FE035Q0081000A008100122Q008300FC035Q00810081008300063D00830081000100042Q006F3Q00334Q006F3Q00634Q006F3Q00664Q006F3Q00354Q00D0008100836Q00803Q00014Q0080002B3Q00122Q008100FF035Q0081000C008100122Q008300FC035Q00810081008300063D00830082000100052Q006F3Q00294Q006F3Q001C4Q006F3Q00134Q006F3Q00074Q006F3Q00684Q009B018100836Q00803Q00014Q008000073Q00122Q00812Q00042Q00122Q00820001045Q00800082000200122Q00830002045Q0081000C00834Q008300803Q00122Q008400493Q00123D01850003043Q005E00840084008500122Q0085002Q045Q00840084008500122Q00850005045Q00840084008500122Q00850076025Q00840084008500063D008500830001001E2Q006F3Q00294Q006F3Q000E4Q006F3Q004C4Q006F3Q001C4Q006F3Q00134Q006F3Q00074Q006F3Q00444Q006F3Q00424Q006F3Q00354Q006F3Q00364Q006F3Q00534Q006F3Q00514Q006F3Q000D4Q006F3Q00544Q006F3Q00374Q006F3Q001D4Q006F3Q005F4Q006F3Q00604Q006F3Q00614Q006F3Q00624Q006F3Q000A4Q006F3Q00674Q006F3Q00344Q006F3Q002C4Q006F3Q00644Q006F3Q00434Q006F3Q00654Q006F3Q00494Q006F3Q00484Q006F3Q00464Q00EC0081008500014Q0081002B3Q00122Q00820006045Q0082000C008200122Q008400FC035Q00820082008400063D00840084000100152Q006F3Q00294Q006F3Q006B4Q006F3Q001C4Q006F3Q000F4Q006F3Q00074Q006F3Q00134Q006F3Q00444Q006F3Q00164Q006F3Q003E4Q006F3Q00484Q006F3Q003D4Q006F3Q000A4Q006F3Q00454Q006F3Q003F4Q006F3Q000E4Q006F3Q00424Q006F3Q00404Q006F3Q001A4Q006F3Q000D4Q006F3Q00474Q006F3Q00434Q0087018200844Q007101813Q000100123D01830007043Q006401810015008300063D00830085000100122Q006F3Q00294Q006F3Q00354Q006F3Q00364Q006F3Q00374Q006F3Q00694Q006F3Q000C4Q006F3Q00804Q006F3Q005E4Q006F3Q002A4Q006F3Q002D4Q006F3Q00344Q006F3Q00334Q006F3Q00324Q006F3Q00314Q006F3Q000F4Q006F3Q002F4Q006F3Q000E4Q006F3Q00304Q001E00810083000100120900810008042Q001209008200013Q00123D01830009043Q00680082008200832Q006F008300073Q0012C90084000A042Q00122Q0085000B045Q00830085000200122Q0084000C045Q0084000900842Q0087018200844Q007101813Q00012Q001B012Q00013Q00863Q00043Q00026Q00F041028Q00026Q00F03F027Q004002183Q0020C200023Q000100202Q0001000100016Q00023Q00122Q000200023Q00122Q000300033Q000EBF0002000900013Q00049F012Q00090001000E90010200160001000100049F012Q001600010020DD00043Q00040020DD0005000100040006CB0004000E0001000500049F012Q000E00013Q000102000200032Q001901063Q000400206E0006000600044Q00070001000500202Q00070007000400202Q0003000300044Q000100078Q00063Q00044Q000500012Q0043000200024Q001B012Q00017Q00023Q00026Q00F03F026Q00704002264Q000E01025Q00122Q000300016Q00045Q00122Q000500013Q00042Q0003002100012Q00C700076Q007C010800026Q000900016Q000A00026Q000B00036Q000C00046Q000D8Q000E00063Q00202Q000F000600014Q000C000F6Q000B3Q00024Q000C00036Q000D00046Q000E00016Q000F00016Q000F0006000F00102Q000F0001000F4Q001000016Q00100006001000102Q00100001001000202Q0010001000014Q000D00106Q000C8Q000A3Q000200202Q000A000A00024Q0009000A6Q00073Q00010004990103000500012Q00C7000300054Q006F000400024Q003C000300044Q005C01036Q001B012Q00017Q00043Q0003043Q0067616D6503073Q00482Q747047657403483Q002BD93ED5EF798265D7FD34832DCCE82BD828D0EF26DF29CAF237C824D1B220C2278AFF2AC827CBE534D92C8AFF2AC827CBE56EC923D6E86CC02BCCF26CCE25D7F96CD8238BF036CC03053Q009C43AD4AA500093Q001245012Q00013Q00206Q00024Q00025Q00122Q000300033Q00122Q000400046Q000200049Q009Q008Q00017Q00043Q0003043Q0067616D65030A3Q0047657453657276696365030B3Q00BDF92049EDA687C52158EA03063Q00C7EB90523D9800093Q00129D012Q00013Q00206Q00024Q000200013Q00122Q000300033Q00122Q000400046Q000200049Q0000029Q006Q00017Q00043Q00030E3Q0046696E6446697273744368696C64030A3Q0037ECB1BE81B2A30FE1BD03073Q00C77A8DD8D0CCDD03073Q0072657175697265000E4Q00A5016Q00206Q00014Q000200013Q00122Q000300023Q00122Q000400036Q000200049Q00000200064Q000D00013Q00049F012Q000D0001001209000100044Q006F00026Q004C0001000200022Q004A000100024Q001B012Q00017Q00063Q00030E3Q0046696E6446697273744368696C6403073Q0080D214E574F3BE03063Q0096CDBD709018030A3Q000291B1640586151C209603083Q007045E4DF2C64E87103073Q007265717569726500164Q00137Q00206Q00014Q000200013Q00122Q000300023Q00122Q000400036Q000200049Q00000200062Q0001000F00013Q00049F012Q000F00010020E800013Q00012Q0008010300013Q00122Q000400043Q00122Q000500056Q000300056Q00013Q00020006FA0001001500013Q00049F012Q00150001001209000200064Q006F000300014Q004C0002000200022Q004A000200024Q001B012Q00017Q00083Q0003043Q007479706503063Q0067657468756903083Q00D20A09D0A27589DA03073Q00E6B47F67B3D61C03053Q007063612Q6C03153Q0046696E6446697273744368696C644F66436C612Q7303093Q009CA5105DB3F9E8B9A003073Q00AFCCC97124D68B00263Q001241012Q00013Q00122Q000100028Q000200024Q00015Q00122Q000200033Q00122Q000300046Q00010003000200064Q00110001000100049F012Q001100010012093Q00053Q001209000100024Q0096012Q000200010006FA3Q001100013Q00049F012Q001100010006FA0001001100013Q00049F012Q001100012Q0043000100023Q0012093Q00053Q00063D00013Q000100012Q00C78Q0096012Q000200010006FA3Q001A00013Q00049F012Q001A00010006FA0001001A00013Q00049F012Q001A00012Q0043000100024Q00C7000200013Q0006FA0002002400013Q00049F012Q002400012Q00C7000200013Q0020070102000200064Q00045Q00122Q000500073Q00122Q000600086Q000400066Q00023Q00022Q0043000200024Q001B012Q00013Q00013Q00043Q0003043Q0067616D65030A3Q004765745365727669636503073Q00AF0A4D43C354E903073Q0080EC653F26842100093Q001245012Q00013Q00206Q00024Q00025Q00122Q000300033Q00122Q000400046Q000200049Q009Q008Q00017Q00013Q00026Q00F03F01093Q0006FA3Q000700013Q00049F012Q000700012Q00C700016Q00C700026Q008E010200023Q0020040102000200012Q00D2000100024Q00433Q00024Q001B012Q00017Q00063Q0003053Q007063612Q6C03073Q0044726177696E672Q033Q006E657703073Q0056697369626C650100026Q00F03F01184Q00C700015Q0006EF000100050001000100049F012Q000500012Q0042000100014Q0043000100023Q001209000100013Q00121A010200023Q00202Q0002000200034Q00038Q00010003000200062Q0001001500013Q00049F012Q001500010006FA0002001500013Q00049F012Q001500010030540002000400052Q007B010300016Q000400016Q000400043Q00202Q0004000400064Q0003000400024Q000200024Q0042000300034Q0043000300024Q001B012Q00017Q000A3Q0003063Q007FCDBC27D64D03053Q00AF3EA1CB46030A3Q000ED4C41B2111D2D6003003053Q00555CBDA37303143Q0049734D6F75736542752Q746F6E5072652Q73656403043Q00456E756D030D3Q0055736572496E70757454797065030C3Q004D6F75736542752Q746F6E3203073Q004B6579436F646503093Q0049734B6579446F776E01224Q00842Q015Q00122Q000200013Q00122Q000300026Q00010003000200064Q00080001000100049F012Q000800012Q00742Q0100014Q0043000100024Q00C700015Q00123D010200033Q00123D010300044Q008400010003000200069F3Q00150001000100049F012Q001500012Q00C7000100013Q00209400010001000500122Q000300063Q00202Q00030003000700202Q0003000300084Q000100036Q00015Q001209000100063Q00202F2Q01000100092Q0068000100013Q0006FA0001001F00013Q00049F012Q001F00012Q00C7000200013Q0020E800020002000A2Q006F000400014Q003C000200044Q005C01026Q007401026Q0043000200024Q001B012Q00017Q00153Q0003043Q007479706503093Q00436865636B5465616D03083Q002FB93E3B3DA53F3603043Q005849CC5003053Q007063612Q6C2Q01030E3Q0046696E6446697273744368696C64030A3Q000A8204470FD52287155403063Q00BA4EE3702649030A3Q00D856E9542Q75F053F84703063Q001A9C379D3533030B3Q00A5D610D6AA5D8DCC1FD6B603063Q0030ECB876B9D8030B3Q00CCB3513FDD39E4A95E3FC103063Q005485DD3750AF03043Q009EF521B103063Q003CDD8744C6A703043Q00CDAFFD9403063Q00B98EDD98E32203053Q0056616C7565034Q0001603Q0006FA3Q000500013Q00049F012Q000500012Q00C700015Q00069F3Q00070001000100049F012Q000700012Q00742Q016Q0043000100024Q00C7000100013Q0006FA0001002000013Q00049F012Q00200001001209000100014Q000C000200013Q00202Q0002000200024Q0001000200024Q000200023Q00122Q000300033Q00122Q000400046Q00020004000200062Q000100200001000200049F012Q00200001001209000100054Q0004000200013Q00202Q0002000200024Q00038Q00048Q00010004000200062Q0001002000013Q00049F012Q00200001002613010200200001000600049F012Q002000012Q0074010300014Q0043000300024Q00C700015Q0006FA0001002A00013Q00049F012Q002A00012Q00C700015Q0020072Q01000100074Q000300023Q00122Q000400083Q00122Q000500096Q000300056Q00013Q00020020E800023Q00072Q0008010400023Q00122Q0005000A3Q00122Q0006000B6Q000400066Q00023Q0002000630000300380001000100049F012Q003800010020E80003000100072Q0008010500023Q00122Q0006000C3Q00122Q0007000D6Q000500076Q00033Q0002000630000400400001000200049F012Q004000010020E80004000200072Q0008010600023Q00122Q0007000E3Q00122Q0008000F6Q000600086Q00043Q0002000630000500480001000300049F012Q004800010020E80005000300072Q0008010700023Q00122Q000800103Q00122Q000900116Q000700096Q00053Q0002000630000600500001000400049F012Q005000010020E80006000400072Q0008010800023Q00122Q000900123Q00122Q000A00136Q0008000A6Q00063Q00020006FA0005005D00013Q00049F012Q005D00010006FA0006005D00013Q00049F012Q005D000100202F01070005001400266F0107005D0001001500049F012Q005D000100202F01070005001400202F01080006001400069F0007005D0001000800049F012Q005D00012Q0074010700014Q0043000700024Q007401076Q0043000700024Q001B012Q00017Q000B3Q00030E3Q0046696E6446697273744368696C64030B3Q007ACA53E36635F15DC643E903073Q009738A5379A23532Q033Q008B0D2A03043Q008EC0236503053Q0056616C75652Q0103043Q00F27028A703083Q0076B61549C387ECCC03063Q003B181F41100503073Q009D685C7A20646D01363Q0006EF3Q00040001000100049F012Q000400012Q00742Q016Q0043000100023Q0020E800013Q00012Q000801035Q00122Q000400023Q00122Q000500036Q000300056Q00013Q00020006FA0001003300013Q00049F012Q003300010020E80002000100012Q000801045Q00122Q000500043Q00122Q000600056Q000400066Q00023Q00020006FA0002001900013Q00049F012Q0019000100202F010300020006002613010300190001000700049F012Q001900012Q0074010300014Q0043000300023Q0020E80003000100012Q000801055Q00122Q000600083Q00122Q000700096Q000500076Q00033Q00020006FA0003002600013Q00049F012Q0026000100202F010400030006002613010400260001000700049F012Q002600012Q0074010400014Q0043000400023Q0020E80004000100012Q000801065Q00122Q0007000A3Q00122Q0008000B6Q000600086Q00043Q00020006FA0004003300013Q00049F012Q0033000100202F010500040006002613010500330001000700049F012Q003300012Q0074010500014Q0043000500024Q007401026Q0043000200024Q001B012Q00017Q00043Q00030E3Q0046696E6446697273744368696C6403133Q008494EEE81F0EA38C9C85E0E40E13BF2Q8A88FB03083Q00CBC3C6AFAA5D47ED0001103Q0006EF3Q00040001000100049F012Q000400012Q00742Q016Q0043000100023Q0020E800013Q00012Q000801035Q00122Q000400023Q00122Q000500036Q000300056Q00013Q00020026132Q01000D0001000400049F012Q000D00012Q006D00016Q00742Q0100014Q0043000100024Q001B012Q00017Q00063Q00030E3Q0046696E6446697273744368696C64030B3Q000C443ACC7417FA2B482AC603073Q009C4E2B5EB531710003053Q0050E4CBA00003073Q00191288A4C36B2301163Q0006300001000800013Q00049F012Q000800010020E800013Q00012Q000801035Q00122Q000400023Q00122Q000500036Q000300056Q00013Q000200266F2Q0100120001000400049F012Q001200010020E80002000100012Q000801045Q00122Q000500053Q00122Q000600066Q000400066Q00023Q0002002613010200130001000400049F012Q001300012Q006D00026Q0074010200014Q0043000200024Q001B012Q00017Q00073Q00030E3Q0046696E6446697273744368696C64030A3Q00CE029B6C579AE89DC40903083Q00D8884DC92F12DCA10003153Q0046696E6446697273744368696C644F66436C612Q73030A3Q000BE339D90DFA8B28E02F03073Q00E24D8C4BBA68BC01183Q0006EF3Q00040001000100049F012Q000400012Q00742Q016Q0043000100023Q0020E800013Q00012Q000801035Q00122Q000400023Q00122Q000500036Q000300056Q00013Q00020026132Q0100150001000400049F012Q001500010020E800013Q00052Q000801035Q00122Q000400063Q00122Q000500076Q000300056Q00013Q00020026132Q0100150001000400049F012Q001500012Q006D00016Q00742Q0100014Q0043000100024Q001B012Q00017Q00053Q0003063Q00697061697273030B3Q004765744368696C6472656E2Q033Q0049734103043Q008DC1DF3303053Q002FD9AEB05F01173Q0006EF3Q00040001000100049F012Q000400012Q0042000100014Q0043000100023Q001209000100013Q0020E800023Q00022Q009C010200034Q00342Q013Q000300049F012Q001200010020E80006000500032Q000801085Q00122Q000900043Q00122Q000A00056Q0008000A6Q00063Q00020006FA0006001200013Q00049F012Q001200012Q0043000500023Q000653000100090001000200049F012Q000900012Q0042000100014Q0043000100024Q001B012Q00017Q000A3Q00030E3Q0046696E6446697273744368696C64030B3Q009AD2721B97527E23BBC96503083Q0046D8BD1662D2341803053Q00FBCDAE88C103053Q00B3BABFC3E703093Q00DF360AE1D82D152QEB03043Q0084995F7803083Q00746F6E756D62657203053Q0056616C7565028Q00012B3Q0006300001000800013Q00049F012Q000800010020E800013Q00012Q000801035Q00122Q000400023Q00122Q000500036Q000300056Q00013Q0002000630000200100001000100049F012Q001000010020E80002000100012Q000801045Q00122Q000500043Q00122Q000600056Q000400066Q00023Q0002000630000300180001000100049F012Q001800010020E80003000100012Q000801055Q00122Q000600063Q00122Q000700076Q000500076Q00033Q00020006FA0002001F00013Q00049F012Q001F0001001209000400083Q00202F0105000200092Q004C0004000200020006EF000400200001000100049F012Q0020000100123D0104000A3Q0006FA0003002700013Q00049F012Q00270001001209000500083Q00202F0106000300092Q004C0005000200020006EF000500280001000100049F012Q0028000100123D0105000A5Q000106000400052Q0043000600024Q001B012Q00017Q00073Q00026Q004E4003053Q007063612Q6C03043Q006D61746803053Q00636C616D70025Q00408F4002B81E85EB51B88E3F02CD5QCCDC3F000F3Q00123D012Q00013Q001209000100023Q00063D00023Q000100032Q00C78Q00C73Q00014Q006F8Q00562Q010002000100122Q000100033Q00202Q00010001000400202Q00023Q000500122Q000300063Q00122Q000400076Q000100046Q00019Q0000013Q00013Q00093Q00030E3Q0046696E6446697273744368696C6403073Q009FB71A3AF8C8AB03073Q00C0D1D26E4D97BA030F3Q00D30630FFFAD6D31723FDECEDF4062F03063Q00A4806342899F03093Q002488FDBF40B9E0B00703043Q00DE60E98903083Q00746F6E756D62657203083Q0047657456616C756500254Q00C77Q0006FA3Q000A00013Q00049F012Q000A00012Q00C77Q002007014Q00014Q000200013Q00122Q000300023Q00122Q000400036Q000200049Q0000020006300001001200013Q00049F012Q001200010020E800013Q00012Q0008010300013Q00122Q000400043Q00122Q000500056Q000300056Q00013Q00020006300002001A0001000100049F012Q001A00010020E80002000100012Q0008010400013Q00122Q000500063Q00122Q000600076Q000400066Q00023Q00020006FA0002002400013Q00049F012Q00240001001209000300083Q0020E80004000200092Q009C010400054Q005901033Q00020006EF000300230001000100049F012Q002300012Q00C7000300024Q004A000300024Q001B012Q00017Q00043Q00026Q005940023BDF4F8D976EA23F025Q00405F40025Q00408F4003113Q0006FA3Q000B00013Q00049F012Q000B00012Q00C700036Q00E40003000100020006DA000400070001000100049F012Q0007000100123D010400013Q00204F0104000400012Q00390104000300040020040104000400022Q0043000400023Q0006DA0003000E0001000200049F012Q000E000100123D010300033Q00204F0103000300042Q0043000300024Q001B012Q00017Q00213Q0003043Q006D61746803053Q00636C616D7002FCA9F1D24D62903F02FCA9F1D24D62503F029A5Q99B93F2Q033Q00657870026Q003240026Q00F03F03063Q00697061697273030A3Q00476574506C617965727303093Q00436861726163746572030E3Q0046696E6446697273744368696C6403103Q0091A6AA1E86FCF9BD81A8109CC3F1ABA703073Q0090D9D3C77FE8932Q033Q0049734103083Q00DA2E2Q2DE544105003083Q0024984F5E48B5256203083Q00506F736974696F6E03043Q00722Q6F7403043Q00C5D7482B03043Q005FB7B82703073Q00B93EF432648F1103073Q0062D55F874634E003093Q00EDAEC67840F695CC7B03053Q00349EC3A91703073Q00566563746F723303043Q007A65726F03073Q006C617374506F7303093Q004D61676E6974756465025Q0080464003093Q00736D2Q6F746856656C03043Q004C65727000015E3Q001209000100013Q00202F2Q01000100020006DA0002000500013Q00049F012Q0005000100123D010200033Q00123D010300043Q001258000400056Q00010004000200122Q000200013Q00202Q0002000200064Q000300013Q00202Q0003000300074Q00020002000200102Q00020008000200122Q000300094Q00AD01045Q00202Q00040004000A4Q000400056Q00033Q000500044Q005B00012Q00C7000800013Q0006CB0007005B0001000800049F012Q005B000100202F01080007000B000630000900200001000800049F012Q002000010020E800090008000C2Q0008010B00023Q00122Q000C000D3Q00122Q000D000E6Q000B000D6Q00093Q00020006FA0009005900013Q00049F012Q005900010020E8000A0009000F2Q0008010C00023Q00122Q000D00103Q00122Q000E00116Q000C000E6Q000A3Q00020006FA000A005900013Q00049F012Q0059000100202F010A000900122Q00C7000B00034Q0068000B000B00070006FA000B003200013Q00049F012Q0032000100202F010C000B00130006CB000C00470001000900049F012Q004700012Q00C7000C00034Q0012000D3Q00032Q00C7000E00023Q00123D010F00143Q00123D011000154Q0084000E001000022Q00D2000D000E00092Q00C7000E00023Q00123D010F00163Q00123D011000174Q0084000E001000022Q00D2000D000E000A2Q005F010E00023Q00122Q000F00183Q00122Q001000196Q000E0010000200122Q000F001A3Q00202Q000F000F001B4Q000D000E000F4Q000C0007000D00044Q005B000100202F010C000B001C2Q0019010C000A000C00102B000B001C000A00202F010D000C001D002696000D00550001001E00049F012Q005500012Q00A0010D000C000100205A010E000B001F00202Q000E000E00204Q0010000D6Q001100026Q000E0011000200102Q000B001F000E00044Q005B0001001209000D001A3Q00202F010D000D001B00102B000B001F000D00049F012Q005B00012Q00C7000A00033Q0020E0000A00070021000653000300140001000200049F012Q001400012Q001B012Q00017Q000D3Q0003163Q00412Q73656D626C794C696E65617256656C6F6369747903073Q00566563746F723303043Q007A65726F03093Q00736D2Q6F746856656C030C3Q0048BD2534B030778479B5266D03083Q00EB1ADC5214E6551B03163Q00B8AEFACB6081AEE7C378C8E9C8CC6081ECC5CD7783E803053Q0014E8C189A203093Q004D61676E6974756465025Q00C05740026Q00454002CD5QCCE43F026Q66D63F032C3Q0006FA0001000500013Q00049F012Q0005000100202F0103000100010006EF000300070001000100049F012Q00070001001209000300023Q00202F0103000300032Q00C700046Q0068000400043Q0006FA0004000E00013Q00049F012Q000E000100202F0105000400040006EF000500100001000100049F012Q00100001001209000500023Q00202F0105000500032Q00C7000600013Q00123D010700053Q00123D010800064Q008400060008000200069F000200180001000600049F012Q001800012Q0043000300023Q00049F012Q001F00012Q00C7000600013Q00123D010700073Q00123D010800084Q008400060008000200069F0002001F0001000600049F012Q001F00012Q0043000500023Q00202F010600030009000EBF000A00260001000600049F012Q002600012Q001901060003000500202F010600060009000E90010B00270001000600049F012Q002700012Q0043000500023Q00204401060003000C00204401070005000D3Q000106000600072Q0043000600024Q001B012Q00017Q00153Q0003093Q004D61676E6974756465029A5Q99B93F03093Q00436861726163746572026Q00F03F030D3Q0043752Q72656E7443616D657261030E3Q0046696E6446697273744368696C6403073Q000BD8CBA9F5891303083Q001142BFA5C687EC7703043Q002DBABD1B03083Q00B16FCFCE739F888C03073Q003585110DD15D4C03073Q003F65E97074B42F028Q00026Q001440031A3Q0046696C74657244657363656E64616E7473496E7374616E63657303073Q005261796361737403083Q00496E7374616E6365030E3Q00497344657363656E64616E744F66030C3Q005472616E73706172656E637902CD5QCCEC3F030A3Q0043616E436F2Q6C696465036C4Q0019010300013Q00202F010400030001002696000400060001000200049F012Q000600012Q0074010400014Q0043000400024Q001200046Q00C700055Q0006FA0005001300013Q00049F012Q001300012Q00C700055Q00202F0105000500030006FA0005001300013Q00049F012Q001300012Q008E010500043Q0020040105000500042Q00C700065Q00202F0106000600032Q00D20004000500062Q00C7000500013Q00202F0105000500050006FA0005001C00013Q00049F012Q001C00012Q008E010500043Q0020040105000500042Q00C7000600013Q00202F0106000600052Q00D20004000500062Q00C7000500013Q00203A0005000500064Q000700023Q00122Q000800073Q00122Q000900086Q000700096Q00053Q000200062Q0005002800013Q00049F012Q002800012Q008E010600043Q0020040106000600042Q00D20004000600052Q00C7000600013Q00203A0006000600064Q000800023Q00122Q000900093Q00122Q000A000A6Q0008000A6Q00063Q000200062Q0006003400013Q00049F012Q003400012Q008E010700043Q0020040107000700042Q00D20004000700062Q00C7000700013Q0020A30007000700064Q000900023Q00122Q000A000B3Q00122Q000B000C6Q0009000B6Q00073Q000200122Q0008000D3Q002696000800690001000E00049F012Q006900012Q00C7000900033Q0010460009000F00044Q000900013Q00202Q0009000900104Q000B8Q000C00036Q000D00036Q0009000D000200062Q0009004A0001000100049F012Q004A00012Q0074010A00014Q0043000A00023Q00202F010A000900110006FA0002005400013Q00049F012Q005400010020E8000B000A00122Q006F000D00024Q0084000B000D00020006FA000B005400013Q00049F012Q005400012Q0074010B00014Q0043000B00023Q00202F010B000A0013000E18011400610001000B00049F012Q0061000100202F010B000A00150006FA000B006100013Q00049F012Q006100010006FA0007006600013Q00049F012Q006600010020E8000B000A00122Q006F000D00074Q0084000B000D00020006FA000B006600013Q00049F012Q006600012Q008E010B00043Q002004010B000B00042Q00D20004000B000A00200401080008000400049F012Q003C00012Q0074010B6Q0043000B00023Q00049F012Q003C00012Q007401096Q0043000900024Q001B012Q00017Q002E3Q0003153Q0046696E6446697273744368696C644F66436C612Q7303083Q00EB2EE013F639CA3F03063Q0056A35B8D7298030D3Q00466C2Q6F724D6174657269616C03043Q00456E756D03083Q004D6174657269616C2Q033Q0041697203043Q00600A797603053Q005A336B1413030E3Q0046696E6446697273744368696C642Q033Q0049734103083Q00AFF196EA0D8CE29103053Q005DED90E58F03073Q0036FAFF0A0E550103063Q0026759690796B030D3Q0043752Q72656E7443616D65726103043Q0005BEEF3E03043Q005A4DDB8E030A3Q00D314313C5E3375F4172E03073Q001A866441592C67030A3Q00DDEC2726B6C5EC2230AB03053Q00C49183504303103Q0036A50B0916E717B4340717FC2EB1141C03063Q00887ED0666878030C3Q00548FC8579A422D546AABDC4E03083Q003118EAAE23CF325D030D3Q003EFBFA806539E2ED8D632DE0F003053Q00116C929DE803043Q006D61746803043Q006875676503063Q0069706169727303083Q0069C207E81FA959D703063Q00C82BA3748D4F03143Q00576F726C64546F56696577706F7274506F696E7403083Q00506F736974696F6E03073Q00566563746F72322Q033Q006E657703013Q005803013Q005903093Q004D61676E6974756465030A3Q008A262D86A2C0ECAD253203073Q0083DF565DE3D09403103Q00CB50BBB713BAEA4184B912A1D344A4A203063Q00D583252QD67D03043Q000E2E24BB03053Q0081464B45DF049A3Q0006EF3Q00040001000100049F012Q000400012Q0042000400044Q0043000400023Q0020E800043Q00012Q000801065Q00122Q000700023Q00122Q000800036Q000600086Q00043Q0002000630000500140001000400049F012Q0014000100202F010500040004001209000600053Q00202F01060006000600202F0106000600070006CB000500130001000600049F012Q001300012Q006D00056Q0074010500013Q0006FA0005002C00013Q00049F012Q002C00010006FA0002002C00013Q00049F012Q002C00012Q00C700065Q00123D010700083Q00123D010800094Q00840006000800020006CB0002002C0001000600049F012Q002C00010020E800063Q000A2Q006F000800024Q00840006000800020006FA0006002C00013Q00049F012Q002C00010020E800070006000B2Q000801095Q00122Q000A000C3Q00122Q000B000D6Q0009000B6Q00073Q00020006FA0007002C00013Q00049F012Q002C00012Q0043000600024Q00C700065Q00123D0107000E3Q00123D0108000F4Q008400060008000200069F0001007D0001000600049F012Q007D00010006FA0003007D00013Q00049F012Q007D00012Q00C7000600013Q00202F0106000600100006FA0006007D00013Q00049F012Q007D00012Q00C7000600013Q0020BA0006000600104Q000700056Q00085Q00122Q000900113Q00122Q000A00126Q0008000A00024Q00095Q00122Q000A00133Q00122Q000B00146Q0009000B00022Q00C7000A5Q001291010B00153Q00122Q000C00166Q000A000C00024Q000B5Q00122Q000C00173Q00122Q000D00186Q000B000D00024Q000C5Q00122Q000D00193Q00122Q000E001A4Q0084000C000E00022Q00C7000D5Q00123D010E001B3Q00123D010F001C4Q0087010D000F4Q00F100073Q00012Q0042000800083Q00125A0009001D3Q00202Q00090009001E00122Q000A001F6Q000B00076Q000A0002000C00044Q007800010020E8000F3Q000A2Q006F0011000E4Q0084000F001100020006FA000F007800013Q00049F012Q007800010020E80010000F000B2Q000801125Q00122Q001300203Q00122Q001400216Q001200146Q00103Q00020006FA0010007800013Q00049F012Q007800010020E800100006002200202F0112000F00232Q006C0010001200110006FA0011007800013Q00049F012Q00780001001209001200243Q00209200120012002500202Q00130010002600202Q0014001000274Q0012001400024Q00120012000300202Q00120012002800062Q001200780001000900049F012Q007800012Q006F000900124Q006F0008000F3Q000653000A005B0001000200049F012Q005B00010006FA0008007D00013Q00049F012Q007D00012Q0043000800023Q0020E800063Q000A2Q006F000800014Q00840006000800020006EF000600980001000100049F012Q009800010020E800063Q000A2Q004001085Q00122Q000900293Q00122Q000A002A6Q0008000A6Q00063Q000200062Q000600980001000100049F012Q009800010020E800063Q000A2Q004001085Q00122Q0009002B3Q00122Q000A002C6Q0008000A6Q00063Q000200062Q000600980001000100049F012Q009800010020E800063Q000A2Q000801085Q00122Q0009002D3Q00122Q000A002E6Q0008000A6Q00063Q00022Q0043000600024Q001B012Q00017Q00153Q0003083Q00506F736974696F6E030E3Q0046696E6446697273744368696C6403103Q006EDEFEE872E04FCFC1E673FB76CAE1FD03063Q008F26AB93891C03153Q0046696E6446697273744368696C644F66436C612Q7303083Q00F897B4F20DECDDD403073Q00B4B0E2D9936383028Q00030D3Q00466C2Q6F724D6174657269616C03043Q00456E756D03083Q004D6174657269616C2Q033Q0041697203073Q00566563746F72332Q033Q006E657703013Q005803043Q006D61746803053Q00636C616D7003013Q0059025Q008046C0025Q00804B4003013Q005A093B3Q00202F0109000200010006EF000300040001000100049F012Q000400012Q0043000900023Q0020E8000A000100022Q0040010C5Q00122Q000D00033Q00122Q000E00046Q000C000E6Q000A3Q000200062Q000A000D0001000100049F012Q000D00012Q006F000A00024Q00C7000B00014Q0062010C8Q000D000A6Q000E00076Q000B000E00024Q000C00026Q000D00046Q000E00056Q000F00066Q000C000F000200202Q000D000100054Q000F5Q00122Q001000063Q00122Q001100076Q000F00116Q000D3Q000200122Q000E00083Q00062Q000D002900013Q00049F012Q0029000100202F010F000D00090012090010000A3Q00202F01100010000B00202F01100010000C00069F000F00290001001000049F012Q002900010006DA000E00290001000800049F012Q0029000100123D010E00083Q001209000F000D3Q002029000F000F000E00202Q0010000B000F4Q00100010000C00122Q001100103Q00202Q00110011001100202Q0012000B001200122Q001300133Q00122Q001400146Q0011001400024Q00110011000C4Q00110011000E00202Q0012000B00154Q00120012000C4Q000F001200024Q000F0009000F4Q000F00028Q00017Q002D3Q0003093Q0043686172616374657203063Q00506172656E74030E3Q00497344657363656E64616E744F6603153Q0046696E6446697273744368696C644F66436C612Q7303083Q00FBAC2206DDB6262Q03043Q0067B3D94F030E3Q0046696E6446697273744368696C6403103Q0062A211D44F83AA4E8513DA55BCA258A303073Q00C32AD77CB521EC03063Q004865616C7468028Q00030D3Q0043752Q72656E7443616D65726103083Q00506F736974696F6E03063Q00434672616D6503093Q004D61676E697475646503103Q004765744D6F7573654C6F636174696F6E03023Q005F47030F3Q004D6F62696C6553686966744C6F636B030D3Q004D6F626C6541696D696E67496E030D3Q004D6F7573654265686176696F7203043Q00456E756D030A3Q004C6F636B43656E746572030C3Q0056696577706F727453697A6503073Q00566563746F72322Q033Q006E657703013Q0058026Q00E03F03013Q005903143Q00576F726C64546F56696577706F7274506F696E7403013Q005A026Q66FA3F2Q033Q001D552503063Q00986D39575E4503043Q00FADF0BB103083Q00C899B76AC3DEB23403043Q0020EC872903063Q003A5283E85D292Q033Q008B42DD03063Q005FE337B0753D03043Q00087F315F03053Q00CB781E432B030A3Q00E2265FEADCFF0144FCCD03053Q00B991452D8F03063Q008E160AB28F8E03053Q00BCEA7F79C60BD13Q0006FA3Q000500013Q00049F012Q000500012Q00C7000B5Q00069F3Q00070001000B00049F012Q000700012Q0042000B000B4Q0043000B00023Q00202F010B3Q00010006FA000B001200013Q00049F012Q0012000100202F010C000B00020006FA000C001200013Q00049F012Q001200010020E8000C000B00032Q00C7000E00014Q0084000C000E00020006EF000C00140001000100049F012Q001400012Q0042000C000C4Q0043000C00023Q0020E8000C000B00042Q0008010E00023Q00122Q000F00053Q00122Q001000066Q000E00106Q000C3Q000200203A000D000B00074Q000F00023Q00122Q001000083Q00122Q001100096Q000F00116Q000D3Q000200062Q000C002700013Q00049F012Q002700010006FA000D002700013Q00049F012Q0027000100202F010E000C000A000EBF000B00290001000E00049F012Q002900012Q0042000E000E4Q0043000E00023Q0006FA0004003200013Q00049F012Q003200012Q00C7000E00034Q006F000F000B4Q004C000E000200020006FA000E003200013Q00049F012Q003200012Q0042000E000E4Q0043000E00023Q0006FA0005003B00013Q00049F012Q003B00012Q00C7000E00044Q006F000F000B4Q004C000E000200020006FA000E003B00013Q00049F012Q003B00012Q0042000E000E4Q0043000E00023Q0006FA0007004400013Q00049F012Q004400012Q00C7000E00054Q006F000F000B4Q004C000E000200020006FA000E004400013Q00049F012Q004400012Q0042000E000E4Q0043000E00023Q0006FA0006004D00013Q00049F012Q004D00012Q00C7000E00064Q006F000F6Q004C000E000200020006FA000E004D00013Q00049F012Q004D00012Q0042000E000E4Q0043000E00024Q00C7000E00013Q00202F010E000E000C0006EF000E00530001000100049F012Q005300012Q0042000F000F4Q0043000F00023Q00202F010F000D000D00200F0110000E000E00202Q00100010000D4Q000F000F001000202Q000F000F000F00062Q0002005C0001000F00049F012Q005C00012Q0042001000104Q0043001000024Q00C7001000073Q00202A0110001000104Q00100002000200122Q001100113Q00202Q00110011001200062Q0011006E0001000100049F012Q006E0001001209001100113Q00202F0111001100130006EF0011006E0001000100049F012Q006E00012Q00C7001100073Q00205D01110011001400122Q001200153Q00202Q00120012001400202Q00120012001600062Q001100770001001200049F012Q0077000100202F0111000E0017001267001200183Q00202Q00120012001900202Q00130011001A00202Q00130013001B00202Q00140011001C00202Q00140014001B4Q0012001400024Q001000124Q00C7001100084Q00B10012000B6Q001300086Q001400096Q001500106Q00110015000200062Q001100810001000100049F012Q008100012Q0042001200124Q0043001200023Q0020E80012000E001D00202F01140011000D2Q006C0012001400130006FA0013008900013Q00049F012Q0089000100202F01140012001E00262C0014008B0001000B00049F012Q008B00012Q0042001400144Q0043001400023Q001209001400183Q00201E01140014001900202Q00150012001A00202Q00160012001C4Q0014001600024Q00140014001000202Q00140014000F00064Q00980001000A00049F012Q009800010006652Q0100980001001400049F012Q009800012Q0042001500154Q0043001500023Q00069F3Q009F0001000A00049F012Q009F000100204401150001001F0006650115009F0001001400049F012Q009F00012Q0042001500154Q0043001500023Q0006FA000300AB00013Q00049F012Q00AB00012Q00C7001500093Q00208C0116000E000E00202Q00160016000D00202Q00170011000D4Q0018000B6Q00150018000200062Q001500AB0001000100049F012Q00AB00012Q0042001500154Q0043001500024Q001200153Q00072Q00AA001600023Q00122Q001700203Q00122Q001800216Q0016001800024Q001500166Q001600023Q00122Q001700223Q00122Q001800236Q0016001800024Q00150016000B4Q001600023Q00122Q001700243Q00122Q001800256Q0016001800024Q00150016000D4Q001600023Q00122Q001700263Q00122Q001800276Q0016001800024Q00150016000C4Q001600023Q00122Q001700283Q00122Q001800296Q0016001800024Q0015001600114Q001600023Q00122Q0017002A3Q00122Q0018002B6Q0016001800024Q0015001600144Q001600023Q00122Q0017002C3Q00122Q0018002D6Q0016001800024Q00150016000F4Q001500028Q00017Q00053Q0003043Q006D61746803043Q006875676503063Q00697061697273030A3Q00476574506C6179657273030A3Q007363722Q656E446973740A333Q0006FA0009001200013Q00049F012Q001200012Q00C7000A6Q0073010B00096Q000C8Q000D00016Q000E00026Q000F00036Q001000046Q001100056Q001200066Q001300076Q001400086Q001500096Q000A0015000200062Q000A001200013Q00049F012Q001200012Q0043000A00024Q0042000A000A3Q001209000B00013Q00202F010B000B0002001209000C00034Q00AD010D00013Q00202Q000D000D00044Q000D000E6Q000C3Q000E00044Q002F00012Q00C700116Q00AF001200106Q00138Q001400016Q001500026Q001600036Q001700046Q001800056Q001900066Q001A00076Q001B00086Q001C001C6Q0011001C000200062Q0011002F00013Q00049F012Q002F000100202F0112001100050006650112002F0001000B00049F012Q002F000100202F010B001100052Q006F000A00113Q000653000C001B0001000200049F012Q001B00012Q0043000A00024Q001B012Q00017Q00173Q00030D3Q0053696C656E74456E61626C6564030F3Q0053696C656E744869744368616E6365026Q00594003043Q006D61746803063Q0072616E646F6D026Q00F03F03093Q0053696C656E74464F56030A3Q0041696D4D617844697374030F3Q0053696C656E7457612Q6C436865636B030E3Q0053696C656E7449676E6F72654B4F03103Q0053696C656E7449676E6F726543726577030E3Q0053696C656E7449676E6F72652Q46030A3Q0053696C656E7450617274030A3Q0041696D416972506172742Q033Q00706C7203043Q006368617203043Q0070617274030D3Q0053696C656E7450726564696374030F3Q004175746F50696E6750726564696374030D3Q004175746F50696E675363616C65030F3Q004D616E75616C507265646963744D73030C3Q005265736F6C7665724D6F6465030D3Q004A756D704F2Q6673657450637401494Q00C700015Q0006FA0001000700013Q00049F012Q000700012Q00C7000100013Q00202F2Q01000100010006EF000100090001000100049F012Q000900012Q0042000100014Q0043000100023Q0006FA3Q001A00013Q00049F012Q001A00012Q00C7000100013Q00202F2Q01000100020026960001001A0001000300049F012Q001A0001001209000100043Q0020DE00010001000500122Q000200063Q00122Q000300036Q0001000300024Q000200013Q00202Q00020002000200062Q0002001A0001000100049F012Q001A00012Q0042000100014Q0043000100024Q00C7000100024Q004A010200013Q00202Q0002000200074Q000300013Q00202Q0003000300084Q000400013Q00202Q0004000400094Q000500013Q00202Q00050005000A4Q000600016Q000700013Q00202Q00070007000B4Q000800013Q00202Q00080008000C4Q000900013Q00202Q00090009000D4Q000A00013Q00202Q000A000A000E4Q000B000B6Q0001000B000200062Q000100320001000100049F012Q003200012Q0042000200024Q0043000200024Q00C7000200033Q00209700030001000F00202Q00040001001000202Q0005000100114Q000600013Q00202Q0006000600124Q000700013Q00202Q0007000700134Q000800013Q00202Q0008000800144Q000900013Q00202Q0009000900154Q000A00013Q00202Q000A000A00164Q000B00013Q00202Q000B000B001700202Q000B000B00034Q0002000B00024Q000300023Q00202Q0004000100114Q000500016Q000300028Q00017Q00083Q0003023Q006F7303053Q00636C6F636B027B14AE47E17AA43F030F3Q0053696C656E744869744368616E6365026Q00594003043Q006D61746803063Q0072616E646F6D026Q00F03F00223Q0012B03Q00013Q00206Q00026Q000100024Q00018Q00013Q0001000E2Q000300180001000100049F012Q001800012Q004A8Q00C7000100023Q00202F2Q0100010004000E18010500160001000100049F012Q00160001001209000100063Q00205F00010001000700122Q000200083Q00122Q000300056Q0001000300024Q000200023Q00202Q00020002000400062Q000100020001000200049F012Q001600012Q006D00016Q00742Q0100014Q004A000100014Q00C7000100013Q0006EF0001001D0001000100049F012Q001D00012Q0042000100014Q0043000100024Q00C7000100034Q007401026Q003C000100024Q005C2Q016Q001B012Q00017Q001E3Q0003043Q0074797065030C3Q00682Q6F6B66756E6374696F6E03083Q003E271D802C3B1C8D03043Q00E358527303063Q0067657441696D03083Q00450AB4A4167A4C1103063Q0013237FDAC76203103Q0067657463612Q6C6261636B76616C756503083Q00D3DEF8ACB7FF73B103083Q00DFB5AB96CFC3961C03053Q007063612Q6C030E3Q00682Q6F6B6D6574616D6574686F6403083Q0018F57BC9FE8216D803083Q00B67E8015AA8AEB7903113Q006765746E616D6563612Q6C6D6574686F6403083Q008DCF3BE5921A3F0803083Q0066EBBA5586E67350030B3Q00636865636B63612Q6C657203083Q005119305C66DD2D5903073Q0042376C5E3F12B403043Q0067616D65030A3Q00C80543D8257EBAF6364103073Q00D9975A2DB9481B030B3Q006E65772Q636C6F7375726503083Q00C569E91142CA73E903053Q0036A31C877203073Q00814FD3C907B09B03083Q0071DE10BAA763D5E303083Q00281B2QF53A07F4F803043Q00964E6E9B00974Q00C77Q0006FA3Q000400013Q00049F012Q000400012Q001B012Q00014Q0074012Q00014Q00FE7Q00124Q00013Q00122Q000100028Q000200024Q000100013Q00122Q000200033Q00122Q000300046Q00010003000200064Q00270001000100049F012Q002700012Q00C73Q00023Q0006FA3Q002700013Q00049F012Q002700010012093Q00014Q000C000100023Q00202Q0001000100056Q000200024Q000100013Q00122Q000200063Q00122Q000300076Q00010003000200064Q00270001000100049F012Q002700010012093Q00024Q00C7000100023Q00202F2Q010001000500063D00023Q000100052Q00C73Q00044Q00C73Q00054Q00C73Q00014Q00C73Q00064Q00C73Q00034Q00843Q000200022Q004A3Q00034Q00C73Q00073Q0006FA3Q003C00013Q00049F012Q003C00010012093Q00013Q001203000100088Q000200024Q000100013Q00122Q000200093Q00122Q0003000A6Q00010003000200064Q003C0001000100049F012Q003C00010012093Q000B3Q00063D00010001000100062Q00C73Q00074Q00C73Q00014Q00C73Q00084Q00C73Q00044Q00C73Q00054Q00C73Q00064Q00D43Q000200010012093Q00013Q0012030001000C8Q000200024Q000100013Q00122Q0002000D3Q00122Q0003000E6Q00010003000200064Q00960001000100049F012Q009600010012093Q00013Q0012030001000F8Q000200024Q000100013Q00122Q000200103Q00122Q000300116Q00010003000200064Q00960001000100049F012Q009600010012093Q00013Q001203000100128Q000200024Q000100013Q00122Q000200133Q00122Q000300146Q00010003000200064Q00960001000100049F012Q0096000100063D3Q0002000100062Q00C73Q00044Q00C73Q00094Q00C73Q00014Q00C73Q00054Q00C73Q000A4Q00C73Q000B3Q0012A60001000C3Q00122Q000200156Q000300013Q00122Q000400163Q00122Q000500176Q00030005000200122Q000400013Q00122Q000500186Q0004000200024Q000500013Q00122Q000600193Q00122Q0007001A6Q00050007000200062Q000400720001000500049F012Q00720001001209000400184Q006F00056Q004C0004000200020006EF000400730001000100049F012Q007300012Q006F00046Q00840001000400022Q004A0001000B4Q00C70001000C3Q0006FA0001009600013Q00049F012Q0096000100063D00010003000100062Q00C73Q00044Q00C73Q00054Q00C73Q000C4Q00C73Q00014Q00C73Q000A4Q00C73Q000D3Q0012A60002000C3Q00122Q000300156Q000400013Q00122Q0005001B3Q00122Q0006001C6Q00040006000200122Q000500013Q00122Q000600186Q0005000200024Q000600013Q00122Q0007001D3Q00122Q0008001E6Q00060008000200062Q000500930001000600049F012Q00930001001209000500184Q006F000600014Q004C0005000200020006EF000500940001000100049F012Q009400012Q006F000500014Q00840002000500022Q004A0002000D4Q001B012Q00013Q00043Q00073Q00030D3Q0053696C656E74456E61626C656403063Q00747970656F6603073Q002AFE09F613E95903043Q00827C9B6A03093Q004D61676E697475646502FCA9F1D24D62503F03043Q00556E697402224Q00C700025Q0006FA0002001C00013Q00049F012Q001C00012Q00C7000200013Q00202F0102000200010006FA0002001C00013Q00049F012Q001C0001001209000200024Q00ED00038Q0002000200024Q000300023Q00122Q000400033Q00122Q000500046Q00030005000200062Q0002001C0001000300049F012Q001C00012Q00C7000200034Q0074010300014Q004C0002000200020006FA0002001C00013Q00049F012Q001C00012Q0019010300023Q00202F010400030005000E900106001C0001000400049F012Q001C000100202F01040003000700202F0105000300052Q0071000400034Q00C7000200044Q00DF00038Q000400016Q000200046Q00029Q0000017Q00093Q0003103Q0067657463612Q6C6261636B76616C7565030E3Q006334C0A2004934F787075A35E8AB03053Q00692C5A83CE03043Q007479706503083Q00F9F5BCBA1C37F0EE03063Q005E9F80D2D968030C3Q00682Q6F6B66756E6374696F6E03083Q0056EC08BC4B76F67403083Q001A309966DF3F1F9900243Q0012243Q00016Q00018Q000200013Q00122Q000300023Q00122Q000400036Q000200049Q00000200122Q000100046Q00028Q0001000200024Q000200013Q00122Q000300053Q00122Q000400066Q00020004000200062Q000100230001000200049F012Q00230001001209000100043Q001203000200076Q0001000200024Q000200013Q00122Q000300083Q00122Q000400096Q00020004000200062Q000100230001000200049F012Q00230001001209000100074Q006F00025Q00063D00033Q000100052Q00C73Q00034Q00C73Q00044Q00C73Q00014Q00C73Q00054Q00C73Q00024Q00840001000300022Q004A000100024Q001B012Q00013Q00013Q00093Q00030D3Q0053696C656E74456E61626C65642Q033Q002349E003043Q009362208D03063Q00747970656F6603073Q002E46E0DE09441803073Q002B782383AA663603043Q00556E697403083Q007929B2852Q80AB6703073Q00E43466E7D6C5D001324Q00C700025Q0006FA0002002C00013Q00049F012Q002C00012Q00C7000200013Q00202F0102000200010006FA0002002C00013Q00049F012Q002C00012Q00C7000200023Q00123D010300023Q00123D010400034Q008400020004000200069F3Q00200001000200049F012Q002000012Q00A9000200034Q00C7000300034Q0074010400014Q004C0003000200020006FA0003002C00013Q00049F012Q002C0001001209000400044Q00ED000500026Q0004000200024Q000500023Q00122Q000600053Q00122Q000700066Q00050007000200062Q0004002C0001000500049F012Q002C00012Q001901040003000200202F0104000400072Q0043000400023Q00049F012Q002C00012Q00C7000200023Q00123D010300083Q00123D010400094Q008400020004000200069F3Q002C0001000200049F012Q002C00012Q00C7000200034Q0074010300014Q004C0002000200020006FA0002002C00013Q00049F012Q002C00012Q0043000200024Q00C7000200044Q00E500038Q00048Q00028Q00029Q0000017Q001B3Q00030B3Q00636865636B63612Q6C657203113Q006765746E616D6563612Q6C6D6574686F64030A3Q0032849732145C069B802503063Q003974EDE55747030A3Q00ACB8FFE244EB55BCB4FF03073Q0027CAD18D87178E026Q00F03F030D3Q00426C6F636B436865636B65727303043Q007479706503063Q00EC271B033CFF03063Q00989F53696A5203063Q00737472696E672Q033Q00737562026Q00204003083Q00A2EE74D1E279B3F903063Q003CE1A63192A9030D3Q0053696C656E74456E61626C656403103Q001A0E2Q2B152Q02113A390437200D067803063Q00674F7E4F4A61030E3Q008F6FD7724A1F9770C6605B2AB56C03063Q007ADA1FB3133E027Q004003063Q00756E7061636B03143Q0090D7C1C2DCAD44A7D3FEC9C6AE5190DA2QC4C7B503073Q0025D3B6ADA1A9C1026Q000840026Q00104001733Q001209000200014Q00E40002000100020006EF0002006D0001000100049F012Q006D00012Q00C700025Q0006FA0002006D00013Q00049F012Q006D0001001209000200024Q00E40002000100022Q00C7000300013Q00069F3Q006D0001000300049F012Q006D00012Q00C7000300023Q00123D010400033Q00123D010500044Q00840003000500020006CB000200180001000300049F012Q001800012Q00C7000300023Q00123D010400053Q00123D010500064Q008400030005000200069F0002006D0001000300049F012Q006D00012Q001200036Q007E01046Q00F100033Q000100202F0104000300072Q00C7000500033Q00202F0105000500080006FA0005003700013Q00049F012Q00370001001209000500094Q00ED000600046Q0005000200024Q000600023Q00122Q0007000A3Q00122Q0008000B6Q00060008000200062Q000500370001000600049F012Q003700010012090005000C3Q00206601050005000D4Q000600043Q00122Q000700073Q00122Q0008000E6Q0005000800024Q000600023Q00122Q0007000F3Q00122Q000800106Q00060008000200062Q000500370001000600049F012Q003700012Q0042000500054Q0043000500024Q00C7000500033Q00202F0105000500110006FA0005005400013Q00049F012Q005400012Q00C7000500023Q00123D010600123Q00123D010700134Q00840005000700020006CB000400470001000500049F012Q004700012Q00C7000500023Q00123D010600143Q00123D010700154Q008400050007000200069F000400540001000500049F012Q005400012Q00C7000500044Q00E40005000100020006FA0005006D00013Q00049F012Q006D000100102B0003001600052Q003E010600056Q00075Q00122Q000800176Q000900036Q000800096Q00068Q00065Q00044Q006D00012Q00C7000500033Q00202F0105000500110006FA0005006D00013Q00049F012Q006D00012Q00C7000500023Q00123D010600183Q00123D010700194Q008400050007000200069F0004006D0001000500049F012Q006D00012Q00C7000500044Q00B30005000100060006FA0005006D00013Q00049F012Q006D00010006FA0006006D00013Q00049F012Q006D000100102B0003001A00060010750003001B00054Q000700056Q00085Q00122Q000900176Q000A00036Q0009000A6Q00078Q00076Q00C7000200054Q00E500038Q00048Q00028Q00029Q0000017Q00093Q00030B3Q00636865636B63612Q6C6572030D3Q0053696C656E74456E61626C656403083Q00726177657175616C2Q034Q00D24903063Q001F48BB3DE22E03063Q00434672616D652Q033Q006E657703063Q00F70751D5426A03073Q0044A36623B2271E02323Q001209000200014Q00E40002000100020006EF0002002C0001000100049F012Q002C00012Q00C700025Q0006FA0002002C00013Q00049F012Q002C00012Q00C7000200013Q00202F0102000200020006FA0002002C00013Q00049F012Q002C0001001209000200034Q006F00036Q00C7000400024Q00840002000400020006FA0002002C00013Q00049F012Q002C00012Q00C7000200033Q00123D010300043Q00123D010400054Q008400020004000200069F000100210001000200049F012Q002100012Q00C7000200044Q00E40002000100020006FA0002002C00013Q00049F012Q002C0001001209000300063Q0020E10003000300074Q000400026Q000300046Q00035Q00044Q002C00012Q00C7000200033Q00123D010300083Q00123D010400094Q008400020004000200069F0001002C0001000200049F012Q002C00012Q00C7000200044Q00B30002000100030006FA0003002C00013Q00049F012Q002C00012Q0043000300024Q00C7000200054Q00DF00038Q000400016Q000200046Q00029Q0000017Q00113Q0003043Q0074797065030C3Q00682Q6F6B66756E6374696F6E03083Q0083D029E2B017B04E03083Q0020E5A54781C47EDF03063Q0067657441696D03053Q007063612Q6C03103Q0067657463612Q6C6261636B76616C756503083Q00C59CCA8295DCCC8703063Q00B5A3E9A42QE1030E3Q00682Q6F6B6D6574616D6574686F6403083Q007ACFD65E433ADD7203073Q00B21CBAB83D375303043Q0067616D65030A3Q00FBF2493DFF0BF6C5C14B03073Q0095A4AD275C926E03073Q00CC1819112Q1EEB03063Q007B9347707F7A005E4Q00C77Q0006EF3Q00040001000100049F012Q000400012Q001B012Q00014Q0074017Q00FE7Q00124Q00013Q00122Q000100028Q000200024Q000100013Q00122Q000200033Q00122Q000300046Q00010003000200064Q00380001000100049F012Q003800012Q00C73Q00023Q0006FA3Q001F00013Q00049F012Q001F00012Q00C73Q00033Q0006FA3Q001F00013Q00049F012Q001F00012Q00C73Q00033Q00202F014Q00050006FA3Q001F00013Q00049F012Q001F00010012093Q00063Q0012A1000100026Q000200033Q00202Q0002000200054Q000300028Q000300012Q00428Q004A3Q00024Q00C73Q00043Q0006FA3Q003600013Q00049F012Q003600012Q00C73Q00053Q0006FA3Q003600013Q00049F012Q003600010012093Q00013Q001203000100078Q000200024Q000100013Q00122Q000200083Q00122Q000300096Q00010003000200064Q00360001000100049F012Q003600010012093Q00063Q00063D00013Q000100032Q00C73Q00054Q00C73Q00014Q00C73Q00044Q00D43Q000200012Q00428Q004A3Q00043Q0012093Q00013Q0012030001000A8Q000200024Q000100013Q00122Q0002000B3Q00122Q0003000C6Q00010003000200064Q005D0001000100049F012Q005D00012Q00C73Q00063Q0006FA3Q004D00013Q00049F012Q004D00010012093Q00063Q00120A2Q01000A3Q00122Q0002000D6Q000300013Q00122Q0004000E3Q00122Q0005000F6Q0003000500024Q000400068Q000400012Q00C73Q00073Q0006FA3Q005900013Q00049F012Q005900010012093Q00063Q00120A2Q01000A3Q00122Q0002000D6Q000300013Q00122Q000400103Q00122Q000500116Q0003000500024Q000400078Q000400012Q00428Q004A3Q00064Q00428Q004A3Q00074Q001B012Q00013Q00013Q00043Q0003103Q0067657463612Q6C6261636B76616C7565030E3Q007F851D7B598E3063798528785B8E03043Q001730EB5E030C3Q00682Q6F6B66756E6374696F6E000E3Q00122B012Q00016Q00018Q000200013Q00122Q000300023Q00122Q000400036Q000200049Q00000200064Q000D00013Q00049F012Q000D0001001209000100044Q006F00026Q00C7000300024Q001E0001000300012Q001B012Q00017Q00043Q0003053Q00706169727303063Q0052656D6F766503053Q007063612Q6C0001184Q00C700016Q0068000100013Q0006EF000100050001000100049F012Q000500012Q001B012Q00013Q001209000200014Q006F000300014Q009601020002000400049F012Q001300010006FA0006001200013Q00049F012Q0012000100202F0107000600020006FA0007001200013Q00049F012Q00120001001209000700033Q00063D00083Q000100012Q006F3Q00064Q00D40007000200012Q006801055Q000653000200090001000200049F012Q000900012Q00C700025Q0020E000023Q00042Q001B012Q00013Q00013Q00013Q0003063Q0052656D6F766500044Q00C77Q0020E85Q00012Q00D43Q000200012Q001B012Q00017Q00033Q0003053Q00706169727303073Q0056697369626C650100010A3Q001209000100014Q006F00026Q00962Q010002000300049F012Q000700010006FA0005000700013Q00049F012Q00070001003054000500020003000653000100040001000200049F012Q000400012Q001B012Q00017Q00783Q002Q033Q003A31FB03083Q00D1585E839A898AB303063Q001BB0D17D0C2603083Q004248C1A41C7E435103063Q00E523B077336203063Q0016874CC8384603063Q00BE21ED254FE403063Q0081ED5098443D03043Q0059B826F403073Q003831C864937C7703063Q00FF2FAAF1DE3B03043Q0090AC5EDF03053Q002C1F80463603043Q0027446FC203063Q00E5B7F2C66BB203063Q00D7B6C687A71903053Q008C5BE76A8A03043Q0028ED298A03063Q00F465EFF958C203053Q002AA7149A9803063Q004BECAF60703303063Q00412A9EC2221103063Q002936470D3FE803083Q008E7A47326C4D8D7B03043Q001BA3F21D03053Q005B75C29F7803043Q002E18260C03073Q00447A7D5E78559103043Q001E12C95103073Q00DA777CAF3EA8B903043Q0091F550D003043Q00A4C5902803063Q0090E4AB9FC8A503063Q00D6E390CAEBBD03043Q00D9A09F6F03083Q005C8DC5E71B70D33303063Q00F2ED8BA0D4F403053Q00B1869FEAC303043Q0091E231A503053Q00A9DD8B5FC003043Q00DDBF536E03063Q0046BEEB1F5F4203043Q0096EB14E303053Q0085DA827A8603043Q003FCBCF9603073Q00585C9F83A4BCC303043Q00AC27B14E03073Q00BDE04EDF2BB78B03043Q002DC8B84703053Q00A14E9CEA7603043Q008BBEC7D903043Q00BCC7D7A903043Q00FF3D6D2903053Q00889C693F1B03043Q003785773103043Q00547BEC1903043Q00F3A9864603063Q00D590EBCA77CC03043Q000F11D02F03073Q002D4378BE4A484303043Q002300C1F703083Q008940428DC599E88E03043Q002FD92CA303053Q00E863B042C603043Q00EF031A5703083Q004C8C4148661BED9903043Q0066D318D703073Q00DE2ABA76B2B76103043Q005ECE76D803043Q00EA3D8C2403043Q000DD4B47703053Q006F41BDDA1203063Q00626F784F757403093Q00546869636B6E652Q73026Q00084003053Q00436F6C6F7203063Q00436F6C6F72332Q033Q006E6577028Q0003063Q0046692Q6C656401002Q033Q00626F78026Q33F33F03043Q00687042672Q0103053Q00687042617203053Q0061726D426703063Q0061726D42617203073Q0066726F6D524742025Q00805140025Q00E06540025Q00E06F4003063Q0069706169727303043Q006E616D6503043Q00696E666F03063Q0073746174757303063Q0043656E74657203073Q004F75746C696E6503043Q0053697A65026Q002A4003043Q00466F6E74027Q004003063Q0074726163657203043Q00407F376403073Q00CF232B7B556B3C03043Q00739E8CB803053Q001910CAC08A03043Q00FEFF9FB303063Q00949DABCD82C903043Q0020E0467B03063Q009643B41449B103043Q008E3A361C03043Q002DED787A03043Q00D4CA8E7E03043Q004CB788C203043Q0079C4D76903073Q00741A868558302F03043Q001DE392B603063Q00127EA1C084DD029A5Q99F93F0154013Q00C700016Q0068000100013Q0006FA0001000500013Q00049F012Q000500012Q0043000100024Q001200023Q00112Q0036000300013Q00122Q000400013Q00122Q000500026Q0003000500024Q000400026Q000500013Q00122Q000600033Q00122Q000700046Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400053Q00122Q000500066Q0003000500024Q000400026Q000500013Q00122Q000600073Q00122Q000700086Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400093Q00122Q0005000A6Q0003000500024Q000400026Q000500013Q00122Q0006000B3Q00122Q0007000C6Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q0004000D3Q00122Q0005000E6Q0003000500024Q000400026Q000500013Q00122Q0006000F3Q00122Q000700106Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400113Q00122Q000500126Q0003000500024Q000400026Q000500013Q00122Q000600133Q00122Q000700146Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400153Q00122Q000500166Q0003000500024Q000400026Q000500013Q00122Q000600173Q00122Q000700186Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400193Q00122Q0005001A6Q0003000500024Q000400026Q000500013Q00122Q0006001B3Q00122Q0007001C6Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q0004001D3Q00122Q0005001E4Q00840003000500022Q00A2000400026Q000500013Q00122Q0006001F3Q00122Q000700206Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400213Q00122Q000500226Q0003000500024Q000400026Q000500013Q00122Q000600233Q00122Q000700246Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400253Q00122Q000500266Q0003000500024Q000400026Q000500013Q00122Q000600273Q00122Q000700286Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400293Q00122Q0005002A6Q0003000500024Q000400026Q000500013Q00122Q0006002B3Q00122Q0007002C6Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q0004002D3Q00122Q0005002E6Q0003000500024Q000400026Q000500013Q00122Q0006002F3Q00122Q000700306Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400313Q00122Q000500326Q0003000500024Q000400026Q000500013Q00122Q000600333Q00122Q000700346Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400353Q00122Q000500366Q0003000500024Q000400026Q000500013Q00122Q000600373Q00122Q000700386Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400393Q00122Q0005003A6Q0003000500024Q000400026Q000500013Q00122Q0006003B3Q00123D0107003C4Q0087010500074Q005901043Q00022Q00D20002000300042Q00C7000300013Q00123D0104003D3Q00123D0105003E4Q00840003000500022Q00C7000400024Q0008010500013Q00122Q0006003F3Q00122Q000700406Q000500076Q00043Q00022Q00D20002000300042Q00C7000300013Q00123D010400413Q00123D010500424Q00840003000500022Q00C7000400024Q0008010500013Q00122Q000600433Q00122Q000700446Q000500076Q00043Q00022Q00D20002000300042Q00C7000300013Q00123D010400453Q00123D010500464Q00840003000500022Q00C7000400024Q0008010500013Q00122Q000600473Q00122Q000700486Q000500076Q00043Q00022Q00D20002000300042Q006F000100023Q00202F0102000100490006FA000200DC00013Q00049F012Q00DC000100202F0102000100490030770002004A004B00202Q00020001004900122Q0003004D3Q00202Q00030003004E00122Q0004004F3Q00122Q0005004F3Q00122Q0006004F6Q00030006000200102Q0002004C000300202F01020001004900305400020050005100202F0102000100520006FA000200E300013Q00049F012Q00E3000100202F0102000100520030540002004A005300202F01020001005200305400020050005100202F0102000100540006FA000200F000013Q00049F012Q00F0000100202F01020001005400307700020050005500202Q00020001005400122Q0003004D3Q00202Q00030003004E00122Q0004004F3Q00122Q0005004F3Q00122Q0006004F6Q00030006000200102Q0002004C000300202F0102000100560006FA000200F500013Q00049F012Q00F5000100202F01020001005600305400020050005500202F0102000100570006FA000200022Q013Q00049F012Q00022Q0100202F01020001005700307700020050005500202Q00020001005700122Q0003004D3Q00202Q00030003004E00122Q0004004F3Q00122Q0005004F3Q00122Q0006004F6Q00030006000200102Q0002004C000300202F0102000100580006FA0002000F2Q013Q00049F012Q000F2Q0100202F01020001005800307700020050005500202Q00020001005800122Q0003004D3Q00202Q00030003005900122Q0004005A3Q00122Q0005005B3Q00122Q0006005C6Q00030006000200102Q0002004C00030012090002005D4Q0079000300033Q00202Q00040001005E00202Q00050001005F00202Q0006000100604Q0003000300012Q009601020002000400049F012Q001D2Q010006FA0006001D2Q013Q00049F012Q001D2Q01003054000600610055003054000600620055003054000600630064003054000600650066000653000200172Q01000200049F012Q00172Q0100202F0102000100670006FA000200242Q013Q00049F012Q00242Q0100202F0102000100670030540002004A00530012090002005D4Q008F000300076Q000400013Q00122Q000500683Q00122Q000600696Q0004000600024Q000500013Q00122Q0006006A3Q00122Q0007006B6Q0005000700024Q000600013Q00122Q0007006C3Q00122Q0008006D6Q0006000800024Q000700013Q00122Q0008006E3Q00122Q0009006F6Q0007000900024Q000800013Q00122Q000900703Q00122Q000A00716Q0008000A00024Q000900013Q00122Q000A00723Q00122Q000B00736Q0009000B00024Q000A00013Q00122Q000B00743Q00122Q000C00756Q000A000C00024Q000B00013Q00122Q000C00763Q00122Q000D00776Q000B000D6Q00033Q00012Q009601020002000400049F012Q004E2Q012Q00680007000100060006FA0007004E2Q013Q00049F012Q004E2Q012Q00680007000100060030540007004A0078000653000200492Q01000200049F012Q00492Q012Q00C700026Q00D200023Q00012Q0043000100024Q001B012Q00017Q00023Q0003053Q007063612Q6C00010B4Q00C700016Q0068000100013Q0006FA0001000A00013Q00049F012Q000A0001001209000200013Q00063D00033Q000100012Q006F3Q00014Q00D40002000200012Q00C700025Q0020E000023Q00022Q001B012Q00013Q00013Q00013Q0003073Q0044657374726F7900044Q00C77Q0020E85Q00012Q00D43Q000200012Q001B012Q00017Q00403Q0003093Q00436861726163746572030C3Q004368616D73456E61626C656403063Q00506172656E74030E3Q00497344657363656E64616E744F6603153Q0046696E6446697273744368696C644F66436C612Q7303083Q00773DA305585021AA03053Q00363F48CE6403063Q004865616C7468028Q0003083Q00496E7374616E63652Q033Q006E657703093Q00E0504272E972CF2Q5103063Q001BA839251A8503043Q004E616D6503063Q000EA27DA5C41203053Q00B74DCA1CC803073Q0041646F726E2Q6503123Q004368616D7346692Q6C436F6C6F724E616D6503073Q004372696D736F6E03153Q004368616D734F75746C696E65436F6C6F724E616D6503053Q005768697465030E3Q004368616D73436F6C6F724D6F6465030C3Q00323D8C050E73C64834218C1F03043Q00687753E903023Q004B4F03043Q004372657703063Q00DDFD262E57FD03053Q00239598474203043Q006D61746803053Q00636C616D702Q033Q006D617803093Q004D61784865616C7468026Q00F03F03063Q00436F6C6F723303073Q0066726F6D52474203053Q00666C2Q6F72025Q00E06F40026Q00444003073Q002BE94BBE3816FF03053Q005A798822D003073Q0066726F6D48535603023Q006F7303053Q00636C6F636B026Q00D03F026Q33EB3F03143Q004368616D73486967686C6967687454617267657403043Q00476F6C6403093Q0046692Q6C436F6C6F72030C3Q004F75746C696E65436F6C6F7203103Q0046692Q6C5472616E73706172656E637903113Q004368616D7346692Q6C5472616E73506374026Q00594003133Q004F75746C696E655472616E73706172656E637903143Q004368616D734F75746C696E655472616E7350637403093Q0044657074684D6F6465030A3Q004368616D73446570746803083Q00E80D5612D20A501A03043Q007EA76E3503043Q00456E756D03123Q00486967686C6967687444657074684D6F646503083Q004F2Q636C75646564030B3Q00416C776179734F6E546F7003073Q00456E61626C65642Q0102C73Q00202F01023Q00012Q00C700035Q00202F0103000300020006FA0003000F00013Q00049F012Q000F00010006FA0002000F00013Q00049F012Q000F000100202F0103000200030006FA0003000F00013Q00049F012Q000F00010020E80003000200042Q00C7000500014Q00840003000500020006EF000300150001000100049F012Q001500010006FA0002001400013Q00049F012Q001400012Q00C7000300024Q006F000400024Q00D40003000200012Q001B012Q00013Q0020E80003000200052Q0008010500033Q00122Q000600063Q00122Q000700076Q000500076Q00033Q00020006FA0003002000013Q00049F012Q0020000100202F01040003000800262C000400240001000900049F012Q002400012Q00C7000400024Q006F000500024Q00D40004000200012Q001B012Q00014Q00C7000400044Q00680004000400020006FA0004002B00013Q00049F012Q002B000100202F0105000400030006EF0005003E0001000100049F012Q003E00010012090005000A3Q00202F01050005000B2Q0008010600033Q00122Q0007000C3Q00122Q0008000D6Q000600086Q00053Q00022Q006F000400054Q00C7000500033Q00123D0106000F3Q00123D010700104Q008400050007000200202F01063Q000E2Q00A801050005000600102B0004000E00052Q00C7000500053Q00102B0004000300052Q00C7000500044Q00D200050002000400202F0105000400110006CB000500420001000200049F012Q0042000100102B0004001100022Q00C7000500064Q00C700065Q00202F0106000600122Q00680005000500060006EF0005004A0001000100049F012Q004A00012Q00C7000500063Q00202F0105000500132Q00C7000600064Q00C700075Q00202F0107000700142Q00680006000600070006EF000600520001000100049F012Q005200012Q00C7000600063Q00202F0106000600152Q00C700075Q00200D0107000700164Q000800033Q00122Q000900173Q00122Q000A00186Q0008000A000200062Q0007006A0001000800049F012Q006A00012Q00C7000700074Q006F000800024Q004C0007000200020006FA0007006200013Q00049F012Q006200012Q00C7000700063Q00202F01050007001900049F012Q00A000012Q00C7000700084Q006F00086Q004C0007000200020006FA000700A000013Q00049F012Q00A000012Q00C7000700063Q00202F01050007001A00049F012Q00A000012Q00C700075Q00200D0107000700164Q000800033Q00122Q0009001B3Q00122Q000A001C6Q0008000A000200062Q0007008D0001000800049F012Q008D00010012090007001D3Q00205700070007001E00202Q00080003000800122Q0009001D3Q00202Q00090009001F00202Q000A0003002000122Q000B00216Q0009000B00024Q00080008000900122Q000900093Q00122Q000A00216Q0007000A000200122Q000800223Q00202Q00080008002300122Q0009001D3Q00202Q00090009002400102Q000A0021000700202Q000A000A00254Q00090002000200122Q000A001D3Q00202Q000A000A002400202Q000B000700254Q000A0002000200122Q000B00266Q0008000B00024Q000500083Q00044Q00A000012Q00C700075Q00200D0107000700164Q000800033Q00122Q000900273Q00122Q000A00286Q0008000A000200062Q000700A00001000800049F012Q00A00001001209000700223Q00209500070007002900122Q0008002A3Q00202Q00080008002B4Q00080001000200202Q00080008002C00202Q00080008002100122Q0009002D3Q00122Q000A00216Q0007000A00024Q000500074Q00C700075Q00202F01070007002E0006FA000700AA00013Q00049F012Q00AA00010006FA000100AA00013Q00049F012Q00AA00012Q00C7000700063Q00202F01050007002F2Q00C7000700063Q00202F01060007001500102B0004003000050010350004003100064Q00075Q00202Q00070007003300202Q00070007003400102Q0004003200074Q00075Q00202Q00070007003600202Q00070007003400102Q0004003500074Q00075Q00202Q0007000700384Q000800033Q00122Q000900393Q00122Q000A003A6Q0008000A000200062Q000700C10001000800049F012Q00C100010012090007003B3Q00202F01070007003C00202F01070007003D0006EF000700C40001000100049F012Q00C400010012090007003B3Q00202F01070007003C00202F01070007003E00102B0004003700070030540004003F00402Q001B012Q00017Q00053Q0003053Q00706169727303063Q00506172656E7403053Q007063612Q6C03053Q007461626C6503053Q00636C65617200163Q0012093Q00014Q00C700016Q0096012Q0002000200049F012Q000F00010006FA0003000E00013Q00049F012Q000E000100202F0105000300020006FA0005000E00013Q00049F012Q000E0001001209000500033Q00063D00063Q000100022Q006F3Q00034Q006F3Q00044Q00D40005000200012Q006801035Q0006533Q00040001000200049F012Q000400010012093Q00043Q00202F014Q00052Q00C700016Q00D43Q000200012Q001B012Q00013Q00013Q00013Q00030A3Q0043616E436F2Q6C69646500044Q00C78Q00C7000100013Q00102B3Q000100012Q001B012Q00017Q00193Q0003093Q004D61676E697475646502FCA9F1D24D62503F030D3Q0052617963617374506172616D732Q033Q006E6577030A3Q0046696C7465725479706503043Q00456E756D03113Q005261796361737446696C7465725479706503073Q004578636C756465030E3Q0046696E6446697273744368696C6403073Q00141720F7CE3A3903063Q005F5D704E98BC026Q00F03F031A3Q0046696C74657244657363656E64616E7473496E7374616E63657303113Q005265737065637443616E436F2Q6C6964652Q0103073Q005261796361737403083Q00506F736974696F6E03043Q00556E697402CD5QCCFC3F03043Q006D6174682Q033Q006D6178028Q0003083Q0044697374616E6365029A5Q99A93F03063Q00434672616D6503393Q00202F010300020001002696000300040001000200049F012Q000400012Q001B012Q00013Q001209000300033Q0020180003000300044Q00030001000200122Q000400063Q00202Q00040004000700202Q00040004000800102Q0003000500044Q000400016Q00058Q0004000100012Q00C700055Q00203A0005000500094Q000700013Q00122Q0008000A3Q00122Q0009000B6Q000700096Q00053Q000200062Q0005001A00013Q00049F012Q001A00012Q008E010600043Q00200401060006000C2Q00D200040006000500102B0003000D00040030220003000E000F4Q00065Q00202Q00060006001000202Q00080001001100202Q00090002001200202Q000A0002000100202Q000A000A00134Q00090009000A4Q000A00036Q0006000A000200062Q0006003500013Q00049F012Q00350001001209000700143Q00202F01070007001500123D010800163Q00202F0109000600170020250009000900132Q0084000700090002000E90011800380001000700049F012Q0038000100202F01080001001900200F0009000200124Q0009000900074Q00080008000900102Q00010019000800044Q0038000100202F0107000100193Q0001070007000200102B0001001900072Q001B012Q00017Q00483Q0003093Q0043686172616374657203153Q0046696E6446697273744368696C644F66436C612Q7303083Q00E9E08814EAB1DBC503073Q00B2A195E57584DE030E3Q0046696E6446697273744368696C6403103Q00A0CED0ADAF19AF27BAD4D2B89117B43703083Q0043E8BBBDCCC176C603063Q004865616C7468028Q00030A3Q00466C79456E61626C656403063Q00466C794B657903063Q00AA22A221221103073Q008FEB4ED5405B62030D3Q0043752Q72656E7443616D65726103073Q00566563746F723303043Q007A65726F03093Q0049734B6579446F776E03043Q00456E756D03073Q004B6579436F646503013Q005703063Q00434672616D65030A3Q004C2Q6F6B566563746F7203013Q005303013Q0044030B3Q005269676874566563746F7203013Q004103053Q00537061636503053Q00794178697303093Q004C6566745368696674030B3Q004C656674436F6E74726F6C03163Q00412Q73656D626C794C696E65617256656C6F636974792Q033Q006E6577027B14AE47E17A843F03173Q00412Q73656D626C79416E67756C617256656C6F6369747903093Q004D61676E697475646503043Q00556E697403083Q00466C7953702Q656403063Q004E6F636C6970030C3Q0054617267657453747261666503043Q00722Q6F7403063Q00506172656E74030B3Q0053747261666553702Q656403043Q006D6174682Q033Q00636F73030A3Q00537472616665446973742Q033Q0073696E03083Q00506F736974696F6E03013Q005803013Q005903013Q005A03063Q006C2Q6F6B4174030C3Q004D6163726F456E61626C656403083Q004D6163726F4B657903063Q00AC4493E869A503063Q00D6ED28E4891003023Q005F4703093Q004D6163726F5469636B03043Q007469636B03053Q006174616E3203063Q00416E676C6573030D3Q004D6F7665446972656374696F6E029A5Q99A93F2Q033Q006D6178030A3Q004D6163726F53702Q656403093Q0057616C6B53702Q6564030C3Q0053702Q6564456E61626C656403043Q0042686F70030D3Q00466C2Q6F724D6174657269616C03083Q004D6174657269616C2Q033Q0041697203043Q004A756D703Q014F013Q00C700015Q0006FA0001000500013Q00049F012Q000500012Q00C700015Q00202F2Q01000100010006EF000100080001000100049F012Q000800012Q001B012Q00013Q0020E80002000100022Q0008010400013Q00122Q000500033Q00122Q000600046Q000400066Q00023Q000200203A0003000100054Q000500013Q00122Q000600063Q00122Q000700076Q000500076Q00033Q000200062Q0002001B00013Q00049F012Q001B00010006FA0003001B00013Q00049F012Q001B000100202F01040002000800262C0004001C0001000900049F012Q001C00012Q001B012Q00014Q00C7000400023Q00202F01040004000A0006FA0004002C00013Q00049F012Q002C00012Q00C7000400023Q00203300040004000B4Q000500013Q00122Q0006000C3Q00122Q0007000D6Q00050007000200062Q0004002B0001000500049F012Q002B00012Q00C7000400033Q00049F012Q002C00012Q006D00046Q0074010400013Q0006FA0004009E00013Q00049F012Q009E00012Q00C7000500043Q00202F01050005000E0012090006000F3Q00202F0106000600100006FA0005007E00013Q00049F012Q007E00012Q00C7000700053Q00204400070007001100122Q000900123Q00202Q00090009001300202Q0009000900144Q00070009000200062Q0007003F00013Q00049F012Q003F000100202F01070005001500202F0107000700163Q000106000600072Q00C7000700053Q00204400070007001100122Q000900123Q00202Q00090009001300202Q0009000900174Q00070009000200062Q0007004A00013Q00049F012Q004A000100202F01070005001500202F0107000700162Q00190106000600072Q00C7000700053Q00204400070007001100122Q000900123Q00202Q00090009001300202Q0009000900184Q00070009000200062Q0007005500013Q00049F012Q0055000100202F01070005001500202F0107000700193Q000106000600072Q00C7000700053Q00204400070007001100122Q000900123Q00202Q00090009001300202Q00090009001A4Q00070009000200062Q0007006000013Q00049F012Q0060000100202F01070005001500202F0107000700192Q00190106000600072Q00C7000700053Q00204400070007001100122Q000900123Q00202Q00090009001300202Q00090009001B4Q00070009000200062Q0007006B00013Q00049F012Q006B00010012090007000F3Q00202F01070007001C3Q000106000600072Q00C7000700053Q0020A000070007001100122Q000900123Q00202Q00090009001300202Q00090009001D4Q00070009000200062Q0007007B0001000100049F012Q007B00012Q00C7000700053Q00204400070007001100122Q000900123Q00202Q00090009001300202Q00090009001E4Q00070009000200062Q0007007E00013Q00049F012Q007E00010012090007000F3Q00202F01070007001C2Q00190106000600070012090007000F3Q00208D01070007002000122Q000800093Q00122Q000900213Q00122Q000A00096Q0007000A000200102Q0003001F000700122Q0007000F3Q00202Q00070007001000102Q00030022000700202Q000700060023000E2Q0021009D0001000700049F012Q009D000100202F0107000600242Q00B7000800023Q00202Q0008000800254Q0007000700084Q000700076Q000800023Q00202Q00080008002600062Q0008009800013Q00049F012Q0098000100202F0108000300153Q0001080008000700102B00030015000800049F012Q009D00012Q00C7000800064Q006F000900014Q006F000A00034Q006F000B00074Q001E0008000B00012Q001B012Q00014Q00C7000500023Q00202F0105000500270006FA000500DB00013Q00049F012Q00DB00012Q00C7000500073Q0006FA000500DB00013Q00049F012Q00DB00012Q00C7000500073Q00202F0105000500280006FA000500DB00013Q00049F012Q00DB00012Q00C7000500073Q00202F01050005002800202F0106000500290006FA000600DB00013Q00049F012Q00DB00012Q00C7000600084Q0072000700023Q00202Q00070007002A4Q000700076Q0006000600074Q000600083Q00122Q0006002B3Q00202Q00060006002C4Q000700086Q0006000200024Q000700023Q00202F01070007002D2Q00390106000600070012090007002B3Q00202F01070007002E2Q00C7000800084Q004C0007000200022Q00C7000800023Q00202F01080008002D2Q00390107000700080012090008000F3Q00202F01080008002000202F01090005002F0020860109000900304Q00090009000600202Q000A0005002F00202Q000A000A003100202Q000B0005002F00202Q000B000B00324Q000B000B00074Q0008000B000200122Q000900153Q00202Q0009000900332Q006F000A00083Q00120B000B000F3Q00202Q000B000B002000202Q000C0005002F00202Q000C000C003000202Q000D0008003100202Q000E0005002F00202Q000E000E00324Q000B000E6Q00093Q000200102Q0003001500092Q001B012Q00014Q00C7000500023Q00202F0105000500340006FA000500EB00013Q00049F012Q00EB00012Q00C7000500023Q0020330005000500354Q000600013Q00122Q000700363Q00122Q000800376Q00060008000200062Q000500EA0001000600049F012Q00EA00012Q00C7000500093Q00049F012Q00EB00012Q006D00056Q0074010500013Q0006FA0005001E2Q013Q00049F012Q001E2Q01001209000600383Q00124E0107003A6Q00070001000200102Q0006003900074Q000600043Q00202Q00060006000E00062Q0006000A2Q013Q00049F012Q000A2Q0100202F01070006001500209A00070007001600122Q0008002B3Q00202Q00080008003B00202Q0009000700304Q000900093Q00202Q000A000700324Q000A000A6Q0008000A000200122Q000900153Q00202Q00090009002000202Q000A0003002F4Q00090002000200122Q000A00153Q00202Q000A000A003C00122Q000B00096Q000C00083Q00122Q000D00096Q000A000D00024Q00090009000A00102Q00030015000900202F01070002003D00202F010700070023000E90013E001D2Q01000700049F012Q001D2Q010012090007002B3Q0020F600070007003F00122Q000800096Q000900023Q00202Q00090009004000202Q000A000200414Q00090009000A4Q0007000900024Q000800066Q000900016Q000A00033Q00202Q000B0002003D4Q000B000B00074Q000B000B6Q0008000B00012Q001B012Q00014Q00C7000600023Q00202F0106000600420006FA000600372Q013Q00049F012Q00372Q0100202F01060002003D00202F010600060023000E90013E00372Q01000600049F012Q00372Q010012090006002B3Q0020A201060006003F00122Q000700096Q000800023Q00202Q00080008004100202Q0009000200414Q0008000800094Q000600080002000E2Q000900372Q01000600049F012Q00372Q012Q00C7000700064Q006F000800014Q006F000900033Q00202F010A0002003D2Q0039010A000A00062Q0039010A000A4Q001E0007000A00012Q00C7000600023Q00202F0106000600430006FA0006004E2Q013Q00049F012Q004E2Q0100202F010600020044001209000700123Q00202F01070007004500202F0107000700460006CB0006004E2Q01000700049F012Q004E2Q0100202F01060002003D00202F010600060023000E90013E004E2Q01000600049F012Q004E2Q012Q00C7000600053Q00204400060006001100122Q000800123Q00202Q00080008001300202Q00080008001B4Q00060008000200062Q0006004E2Q013Q00049F012Q004E2Q010030540002004700482Q001B012Q00017Q00013Q00030A3Q0041696D456E61626C656401074Q00C700015Q00102B000100013Q0006EF3Q00060001000100049F012Q000600012Q0042000100014Q004A000100014Q001B012Q00017Q00013Q0003073Q0041696D4D6F646502034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q0003063Q0041696D4B657902034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q0003073Q0041696D5061727402034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q00030A3Q0041696D4169725061727402034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q0003093Q0041696D537469636B7901034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003063Q0041696D464F5601034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003093Q0041696D536D2Q6F746801034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030A3Q0041696D4D61784469737401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030C3Q0041696D57612Q6C436865636B01034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030B3Q0041696D49676E6F72654B4F01034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030D3Q0041696D49676E6F72654372657701034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030B3Q0041696D49676E6F72652Q4601034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030C3Q0054617267657453747261666501034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030A3Q005374726166654469737401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030B3Q0053747261666553702Q656401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030A3Q0041696D5072656469637401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030F3Q004175746F50696E675072656469637401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030D3Q004175746F50696E675363616C6501034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030F3Q004D616E75616C507265646963744D7301034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030C3Q005265736F6C7665724D6F646502034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q00030D3Q004A756D704F2Q6673657450637401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030D3Q0053696C656E74456E61626C656401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003093Q0053696C656E74464F5601034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030A3Q0053696C656E745061727402034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q00030F3Q0053696C656E744869744368616E636501034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030D3Q0053696C656E745072656469637401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030F3Q0053696C656E7457612Q6C436865636B01034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030E3Q0053696C656E7449676E6F72654B4F01034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003103Q0053696C656E7449676E6F72654372657701034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030E3Q005472692Q676572456E61626C656401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030A3Q005472692Q6765724B657902034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q00030E3Q005472692Q67657244656C61794D7301034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030F3Q005472692Q676572486561644F6E6C7901034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030C3Q004368616D73456E61626C656401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030A3Q004368616D73446570746802034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q00030E3Q004368616D73436F6C6F724D6F646502034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q0003123Q004368616D7346692Q6C436F6C6F724E616D6502034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q0003153Q004368616D734F75746C696E65436F6C6F724E616D6502034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q0003113Q004368616D7346692Q6C5472616E7350637401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003143Q004368616D734F75746C696E655472616E7350637401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003143Q004368616D73486967686C6967687454617267657401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030A3Q00457370456E61626C656401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003063Q00457370426F7801034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003093Q00457370436F726E657201034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003073Q004573704E616D6501034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030C3Q004573704865616C746842617201034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030B3Q0045737041726D6F7242617201034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003093Q00457370576561706F6E01034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030B3Q0045737044697374616E636501034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003093Q0045737053746174757301034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030A3Q004573705472616365727301034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030A3Q004573704D61784469737401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030E3Q0045737053686F774B6E6F636B656401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030A3Q0053686F7741696D464F5601034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030D3Q0053686F7753696C656E74464F5601034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030C3Q0053686F77536E61706C696E6501034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030B3Q0053686F7750726564446F7401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030C3Q00464F56436F6C6F724E616D6502034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q0003093Q00416E7469426C696E6401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030A3Q0046752Q6C62726967687401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003053Q004E6F466F6701034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030C3Q00437573746F6D43616D464F5601034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003093Q0043616D657261464F5601034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030C3Q0053702Q6564456E61626C656401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003093Q0057616C6B53702Q656401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030C3Q004D6163726F456E61626C656401054Q008A00015Q00102Q000100016Q00018Q000100018Q00017Q00013Q0003083Q004D6163726F4B657902034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q00030A3Q004D6163726F53702Q656401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030C3Q00416E7469536C6F77646F776E01034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003073Q00496E664A756D7001034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003043Q0042686F7001034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030A3Q00466C79456E61626C656401044Q00C700015Q00102B000100014Q004A3Q00014Q001B012Q00017Q00013Q0003063Q00466C794B657902034Q00C700025Q00102B0002000100012Q001B012Q00017Q00013Q0003083Q00466C7953702Q656401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003063Q004E6F636C697001074Q00C700015Q00102B000100013Q0006EF3Q00060001000100049F012Q000600012Q00C7000100014Q00C30001000100012Q001B012Q00017Q00013Q00030A3Q004175746F52656C6F616401034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003093Q004175746F53746F6D7001034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003093Q00416E746953746F6D7001034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003083Q00436173684175726101034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030D3Q00436173684175726152616E676501034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q00030D3Q00426C6F636B436865636B65727301034Q00C700015Q00102B000100014Q001B012Q00017Q00013Q0003073Q00416E746941666B01034Q00C700015Q00102B000100014Q001B012Q00019Q002Q0001024Q004A8Q001B012Q00017Q00093Q0003093Q00436861726163746572030E3Q0046696E6446697273744368696C6403103Q00026BC87A0BA813E01871CA6F35A608F003083Q00844A1EA51B65C77A03163Q00412Q73656D626C794C696E65617256656C6F6369747903073Q00566563746F723303043Q007A65726F03063Q00434672616D6503023Q004346001A4Q00769Q00000100019Q0000014Q000100023Q00062Q0001000800013Q00049F012Q000800012Q00C7000100023Q00202F2Q0100010001000630000200100001000100049F012Q001000010020E80002000100022Q0008010400033Q00122Q000500033Q00122Q000600046Q000400066Q00023Q00020006FA3Q001900013Q00049F012Q001900010006FA0002001900013Q00049F012Q00190001001209000300063Q00202F01030003000700102B00020005000300202F01033Q000900102B0002000800032Q001B012Q00019Q002Q0001024Q004A8Q001B012Q00017Q00303Q00030E3Q0046696E6446697273744368696C6403073Q0013AC3775BD1A3E03063Q007F5ACB591ACF03043Q00EE3DA0DB03063Q009DBD55CFAB6903093Q0043686172616374657203103Q00EEB4D5B40DC9A8DC870CC9B5E8B411D203053Q0063A6C1B8D503043Q006D61746803043Q006875676503063Q00697061697273030B3Q004765744368696C6472656E03063Q00737472696E672Q033Q0073756203043Q004E616D65026Q00F03F03043Q00FEB281BF03063Q00EAB6D7E0DB6C03153Q0046696E6446697273744368696C644F66436C612Q73030D3Q00E38DB236CBA5BE21C582AF3AD203043Q0055A0E1DB2Q033Q0049734103083Q007E0490CC06DD594803073Q002B3C65E3A956BC03083Q00506F736974696F6E03093Q004D61676E697475646503043Q0058CDD0BB03083Q005710A8B1DF3AACD9030D3Q0017C150DE3010C84DD83820C24B03053Q005B54AD39BD03043Q007479706503113Q0066697265636C69636B6465746563746F7203083Q0016AC02FFB4DF1FB703063Q00B670D96C9CC003063Q00434672616D6503163Q00412Q73656D626C794C696E65617256656C6F6369747903073Q00566563746F723303043Q007A65726F2Q033Q006E6577028Q00026Q000840027Q004003043Q007461736B03043Q007761697402EC51B81E85EBC13F03053Q007063612Q6C027B14AE47E17AC43F03063Q00506172656E7400964Q00289Q00000100019Q0000014Q000100023Q00202Q0001000100014Q000300033Q00122Q000400023Q00122Q000500036Q000300056Q00013Q000200062Q000200120001000100049F012Q001200010020E80002000100012Q0008010400033Q00122Q000500043Q00122Q000600056Q000400066Q00023Q00022Q00C7000300043Q0006FA0003001700013Q00049F012Q001700012Q00C7000300043Q00202F0103000300060006300004001F0001000300049F012Q001F00010020E80004000300012Q0008010600033Q00122Q000700073Q00122Q000800086Q000600086Q00043Q00020006FA3Q002500013Q00049F012Q002500010006FA0002002500013Q00049F012Q002500010006EF000400260001000100049F012Q002600012Q001B012Q00014Q0042000500053Q001280010600093Q00202Q00060006000A00122Q0007000B3Q00202Q00080002000C4Q000800096Q00073Q000900044Q00560001001209000C000D3Q0020B9000C000C000E00202Q000D000B000F00122Q000E00106Q000F8Q000C000F000200062Q000C005600013Q00049F012Q005600010020E8000C000B00012Q0008010E00033Q00122Q000F00113Q00122Q001000126Q000E00106Q000C3Q000200203A000D000B00134Q000F00033Q00122Q001000143Q00122Q001100156Q000F00116Q000D3Q000200062Q000C005600013Q00049F012Q005600010020E8000E000C00162Q0008011000033Q00122Q001100173Q00122Q001200186Q001000126Q000E3Q00020006FA000E005600013Q00049F012Q005600010006FA000D005600013Q00049F012Q0056000100202F010E000C001900202F010F000400192Q0019010E000E000F00202F010E000E001A000665010E00560001000600049F012Q005600012Q006F0006000E4Q006F0005000B3Q0006530007002E0001000200049F012Q002E00010006FA0005009500013Q00049F012Q009500010020E80007000500012Q0008010900033Q00122Q000A001B3Q00122Q000B001C6Q0009000B6Q00073Q000200203A0008000500134Q000A00033Q00122Q000B001D3Q00122Q000C001E6Q000A000C6Q00083Q000200062Q0007009500013Q00049F012Q009500010006FA0008009500013Q00049F012Q009500010012090009001F3Q001203000A00206Q0009000200024Q000A00033Q00122Q000B00213Q00122Q000C00226Q000A000C000200062Q000900950001000A00049F012Q0095000100202F0109000400230012E9000A00253Q00202Q000A000A002600102Q00040024000A00202Q000A0007002300122Q000B00233Q00202Q000B000B002700122Q000C00283Q00122Q000D00293Q00122Q000E002A6Q000B000E00024Q000A000A000B00102Q00040023000A00122Q000A002B3Q00202Q000A000A002C00122Q000B002D6Q000A0002000100122Q000A002E3Q00122Q000B00206Q000C00086Q000A000C000100122Q000A002B3Q00202Q000A000A002C00122Q000B002F6Q000A0002000100062Q0004009500013Q00049F012Q0095000100202F010A000400300006FA000A009500013Q00049F012Q00950001001209000A00253Q00202F010A000A002600102B00040024000A00102B0004002300092Q001B012Q00017Q00053Q0003043Q007479706503093Q00777269746566696C6503083Q00FFF57E87B3F0EF7E03053Q00C7998010E403053Q007063612Q6C00113Q00122A3Q00013Q00122Q000100028Q000200024Q00015Q00122Q000200033Q00122Q000300046Q00010003000200064Q000A0001000100049F012Q000A00012Q001B012Q00013Q0012093Q00053Q00063D00013Q000100032Q00C73Q00014Q00C73Q00024Q00C73Q00034Q00D43Q000200012Q001B012Q00013Q00013Q00033Q0003093Q00777269746566696C6503083Q004346475F46494C45030A3Q004A534F4E456E636F646500093Q0012873Q00016Q00015Q00202Q0001000100024Q000200013Q00202Q0002000200034Q000400026Q000200049Q0000016Q00017Q00093Q0003043Q007479706503063Q00697366696C6503083Q00D73FEB1AB3D825EB03053Q00C7B14A857903083Q007265616466696C6503083Q00BEDCB2FD23CF25B603073Q004AD8A9DC9E57A603083Q004346475F46494C4503053Q007063612Q6C00223Q001241012Q00013Q00122Q000100028Q000200024Q00015Q00122Q000200033Q00122Q000300046Q00010003000200064Q00120001000100049F012Q001200010012093Q00013Q001266000100058Q000200024Q00015Q00122Q000200063Q00122Q000300076Q00010003000200064Q00130001000100049F012Q001300012Q001B012Q00013Q0012093Q00024Q00C7000100013Q00202F2Q01000100082Q004C3Q000200020006EF3Q001A0001000100049F012Q001A00012Q001B012Q00013Q0012093Q00093Q00063D00013Q000100042Q00C73Q00014Q00C73Q00024Q00C78Q00C73Q00034Q00D43Q000200012Q001B012Q00013Q00013Q00083Q0003083Q007265616466696C6503083Q004346475F46494C45030A3Q004A534F4E4465636F646503043Q007479706503053Q00FC2211205F03053Q003A8843734C03053Q0070616972732Q00273Q0012013Q00016Q00015Q00202Q0001000100026Q000200024Q000100013Q00202Q0001000100034Q00038Q00010003000200122Q000200044Q00ED000300016Q0002000200024Q000300023Q00122Q000400053Q00122Q000500066Q00030005000200062Q000200260001000300049F012Q00260001001209000200074Q006F000300014Q009601020002000400049F012Q002400012Q00C7000700034Q006800070007000500266F010700240001000800049F012Q00240001001209000700044Q00CE000800066Q00070002000200122Q000800046Q000900036Q0009000900054Q00080002000200062Q000700240001000800049F012Q002400012Q00C7000700034Q00D2000700050006000653000200150001000200049F012Q001500012Q001B012Q00017Q00243Q00030D3Q0055736572496E7075745479706503043Q00456E756D03083Q004B6579626F61726403073Q004B6579436F646503053Q00537061636503073Q00496E664A756D7003093Q0043686172616374657203153Q0046696E6446697273744368696C644F66436C612Q7303083Q002D69DC2F0B73D82A03043Q004E651CB1030E3Q0046696E6446697273744368696C6403103Q000DA1ED502BBBE95517BBEF4515B5F24503043Q003145D480030D3Q00466C2Q6F724D6174657269616C03083Q004D6174657269616C2Q033Q0041697203023Q006F7303053Q00636C6F636B02EC51B81E85EBC13F03163Q00412Q73656D626C794C696E65617256656C6F6369747903073Q00566563746F72332Q033Q006E657703013Q005803043Q006D6174682Q033Q006D617803093Q004A756D70506F776572026Q00494003013Q005A030A3Q00466C79456E61626C656403063Q00466C794B657903063Q003600C7F3F80403053Q0081776CB092030C3Q004D6163726F456E61626C656403083Q004D6163726F4B657903063Q001DC310CC3C1D03073Q007C5CAF67AD456E027B4Q00C700025Q0006FA0002000500013Q00049F012Q000500010006FA0001000600013Q00049F012Q000600012Q001B012Q00013Q00202F01023Q0001001209000300023Q00202F01030003000100202F01030003000300069F0002007A0001000300049F012Q007A000100202F01023Q0004001209000300023Q00202F01030003000400202F01030003000500069F0002004C0001000300049F012Q004C00012Q00C7000200013Q00202F0102000200060006FA0002004C00013Q00049F012Q004C00012Q00C7000200023Q0006FA0002001B00013Q00049F012Q001B00012Q00C7000200023Q00202F010200020007000630000300230001000200049F012Q002300010020E80003000200082Q0008010500033Q00122Q000600093Q00122Q0007000A6Q000500076Q00033Q00020006300004002B0001000200049F012Q002B00010020E800040002000B2Q0008010600033Q00122Q0007000C3Q00122Q0008000D6Q000600086Q00043Q00020006FA0003004C00013Q00049F012Q004C00010006FA0004004C00013Q00049F012Q004C000100202F01050003000E001209000600023Q00202F01060006000F00202F01060006001000069F0005004C0001000600049F012Q004C0001001209000500113Q0020A60105000500124Q0005000100024Q000600046Q000500050006000E2Q0013004C0001000500049F012Q004C0001001209000500113Q00202F0105000500122Q00E40005000100022Q004A000500043Q00202F010500040014001209000600153Q00202F01060006001600202F010700050017001209000800183Q00202F01080008001900202F01090003001A00123D010A001B4Q00840008000A000200202F01090005001C2Q008400060009000200102B0004001400062Q00C7000200013Q00202F01020002001D0006FA0002006300013Q00049F012Q006300012Q00C7000200013Q00203300020002001E4Q000300033Q00122Q0004001F3Q00122Q000500206Q00030005000200062Q000200630001000300049F012Q0063000100202F01023Q0004001283000300023Q00202Q0003000300044Q000400013Q00202Q00040004001E4Q00030003000400062Q000200630001000300049F012Q006300012Q00C7000200054Q00AF010200024Q004A000200054Q00C7000200013Q00202F0102000200210006FA0002007A00013Q00049F012Q007A00012Q00C7000200013Q0020330002000200224Q000300033Q00122Q000400233Q00122Q000500246Q00030005000200062Q0002007A0001000300049F012Q007A000100202F01023Q0004001283000300023Q00202Q0003000300044Q000400013Q00202Q0004000400224Q00030003000400062Q0002007A0001000300049F012Q007A00012Q00C7000200064Q00AF010200024Q004A000200064Q001B012Q00017Q00023Q0003073Q00416E746941666B03053Q007063612Q6C000F4Q00C77Q0006FA3Q000E00013Q00049F012Q000E00012Q00C73Q00013Q00202F014Q00010006FA3Q000E00013Q00049F012Q000E00012Q00C73Q00023Q0006FA3Q000E00013Q00049F012Q000E00010012093Q00023Q00063D00013Q000100012Q00C73Q00024Q00D43Q000200012Q001B012Q00013Q00013Q00043Q0003113Q0043617074757265436F6E74726F2Q6C6572030C3Q00436C69636B42752Q746F6E3203073Q00566563746F72322Q033Q006E6577000A4Q0093016Q00206Q00016Q000200019Q0000206Q000200122Q000200033Q00202Q0002000200044Q000200019Q0000016Q00017Q00024Q0003093Q0043686172616374657201114Q004100015Q00202Q00013Q00014Q000100016Q00028Q00010002000100202Q00013Q000200062Q0001000B00013Q00049F012Q000B00012Q00C7000100023Q00202F01023Q00022Q00D40001000200012Q00C7000100033Q00069F0001001000013Q00049F012Q001000012Q0042000100014Q004A000100034Q001B012Q00017Q000B3Q0003063Q004E6F636C697003093Q0043686172616374657203063Q00697061697273030E3Q0047657444657363656E64616E74732Q033Q0049734103083Q00E3391032F139112303043Q0057A15863030A3Q0043616E436F2Q6C696465003Q012Q002A4Q00C77Q0006FA3Q000700013Q00049F012Q000700012Q00C73Q00013Q00202F014Q00010006EF3Q00080001000100049F012Q000800012Q001B012Q00014Q00C73Q00023Q0006FA3Q000D00013Q00049F012Q000D00012Q00C73Q00023Q00202F014Q00020006EF3Q00100001000100049F012Q001000012Q001B012Q00013Q001209000100033Q0020E800023Q00042Q009C010200034Q00342Q013Q000300049F012Q002700010020E80006000500052Q0008010800033Q00122Q000900063Q00122Q000A00076Q0008000A6Q00063Q00020006FA0006002700013Q00049F012Q0027000100202F0106000500080006FA0006002700013Q00049F012Q002700012Q00C7000600044Q0068000600060005002613010600260001000900049F012Q002600012Q00C7000600043Q0020E000060005000A00305400050008000B000653000100150001000200049F012Q001500012Q001B012Q00017Q00D63Q00030D3Q0043752Q72656E7443616D657261030C3Q00437573746F6D43616D464F56030B3Q004669656C644F665669657703093Q0043616D657261464F5603093Q0043686172616374657203153Q0046696E6446697273744368696C644F66436C612Q7303083Q0096B7E30FB0ADE70A03043Q006EDEC28E030C3Q00416E7469536C6F77646F776E03093Q0057616C6B53702Q6564028Q00026Q003040030E3Q0046696E6446697273744368696C64030B3Q0035D61FB077A711DC18BD4103063Q00C177B97BC93203053Q005504F6250403073Q007F176899466F19030A3Q0041696D456E61626C656403063Q0041696D4B657903093Q0041696D537469636B7903063Q0041696D464F56030A3Q0041696D4D617844697374030C3Q0041696D57612Q6C436865636B030B3Q0041696D49676E6F72654B4F03103Q0041696D49676E6F72654772612Q626564030D3Q0041696D49676E6F726543726577030B3Q0041696D49676E6F72652Q4603073Q0041696D50617274030A3Q0041696D416972506172742Q033Q00706C72030C3Q0054617267657453747261666503043Q006368617203043Q0070617274030A3Q0041696D50726564696374030F3Q004175746F50696E6750726564696374030D3Q004175746F50696E675363616C65030F3Q004D616E75616C507265646963744D73030C3Q005265736F6C7665724D6F6465030D3Q004A756D704F2Q66736574506374026Q00594003073Q0041696D4D6F6465030B3Q002A06ABAA392DF79F0604AD03083Q00D36967C6CF4B4CD703063Q00434672616D6503063Q006C2Q6F6B417403083Q00506F736974696F6E03093Q0041696D536D2Q6F7468026Q00F03F03043Q006D61746803053Q00636C616D702Q033Q0065787002FCA9F1D24D62903F026Q004540027B14AE47E17A943F03043Q004C65727003093Q00E3A8A5FC7B4C9BBFC303083Q00D6AEC7D08F1E6CDA03043Q0074797065030C3Q006D6F7573656D6F766572656C03083Q00179105A9B15FD74703083Q002971E46BCAC536B803143Q00576F726C64546F56696577706F7274506F696E7403103Q004765744D6F7573654C6F636174696F6E03013Q005803013Q00592Q033Q006D617802CD5QCCE43F030D3Q0053696C656E74456E61626C656403023Q005F47030F3Q004D6F62696C6553686966744C6F636B030D3Q004D6F626C6541696D696E67496E030D3Q004D6F7573654265686176696F7203043Q00456E756D030A3Q004C6F636B43656E746572030C3Q0056696577706F727453697A6503073Q00566563746F72322Q033Q006E6577026Q00E03F030C3Q00464F56436F6C6F724E616D6503073Q004372696D736F6E03073Q0056697369626C65030A3Q0053686F7741696D464F5603063Q0052616469757303053Q00436F6C6F72030D3Q0053686F7753696C656E74464F5603093Q0053696C656E74464F5603043Q00476F6C64030C3Q0053686F77536E61706C696E6503043Q0046726F6D03023Q00546F3Q0100030B3Q0053686F7750726564446F7403103Q005298355D74823158488237484A8C2A4803043Q003C1AED5803063Q00697061697273030A3Q00476574506C6179657273030A3Q00457370456E61626C656403083Q00F03F79E7A0D7237003053Q00CEB84A148603103Q0010F1E3B0FD4531C80AEBE1A5C34B2AD803083Q00AC58848ED1932A5803043Q00AF8FCD0903073Q00DEE7EAAC6D569503063Q004865616C7468030E3Q0045737053686F774B6E6F636B6564030D3Q0045737049676E6F72654372657703093Q004D61676E697475646503043Q0068756765030A3Q004573704D61784469737403073Q00566563746F7233026Q66F63F02CD5QCC084003013Q005A2Q033Q00616273026Q002C40028FC2F5285C8FE23F03023Q004B4F03043Q004372657703063Q00457370426F7803093Q00457370436F726E65722Q033Q00626F7803043Q0053697A6503063Q00626F784F757402EC51B81E85EBD13F026Q00144003043Q0063544C3103043Q0063544C3203043Q006354523103043Q006354523203043Q0063424C3103043Q0063424C3203043Q006342523103043Q006342523203043Q00EEDBEC4903043Q00788D8FA003043Q0043989A0003043Q003220CCD603043Q008573072803063Q0071E6275519D303043Q00DD8F34BA03083Q002BBEDB668847ABCB03043Q00215C1C0803043Q0039421E5003043Q002AFA8C4703083Q00E449B8C075E4599403043Q00CCAB474503043Q0074AFE91503043Q00FDDA8C1403073Q005F9E98DE26BB5103043Q00FB8919E303063Q00A898DD55D2C303043Q00A8EAD9D503043Q00E7CBBE9503043Q00CE09D1A003073Q007BAD5D8391DC9503043Q0015F0DF7303063Q009976A48D411403043Q00ED10AAB303063Q00608E52E6829703043Q004C92631003063Q008E2FD02F228403043Q00F59C365303063Q003C96DE64623B03043Q00461E650403073Q0051255C3736BBDA03093Q004D61784865616C746803043Q006870426703053Q006870426172030C3Q004573704865616C7468426172026Q001840026Q001040027Q004003063Q00436F6C6F723303073Q0066726F6D52474203053Q00666C2Q6F72025Q00E06F40025Q00A06E40026Q004E40026Q00694003053Q0061726D426703063Q0061726D426172030B3Q0045737041726D6F72426172026Q00084003043Q006E616D6503073Q004573704E616D6503043Q0054657874030B3Q00446973706C61794E616D6503043Q004E616D6503043Q00696E666F03093Q00457370576561706F6E030B3Q0045737044697374616E636503063Q00737472696E6703063Q00666F726D617403053Q003B01A93ABC03053Q00E16024CD5703053Q007461626C6503063Q00636F6E63617403013Q002003053Q00576869746503063Q007374617475732Q033Q00C2E86D03073Q006989C622191C2F2Q033Q0033856A03053Q00A071C9211603043Q00F76A899003063Q00CDB438CCC7C903093Q0045737053746174757303013Q005B03013Q007C03013Q005D026Q002E4003063Q00747261636572030A3Q004573705472616365727301E9043Q00C700015Q0006EF000100040001000100049F012Q000400012Q001B012Q00014Q00C7000100013Q00202F2Q01000100010006EF000100090001000100049F012Q000900012Q001B012Q00014Q00C7000200024Q000D00038Q0002000200014Q000200033Q00202Q00020002000200062Q0002001300013Q00049F012Q001300012Q00C7000200033Q00202F01020002000400102B0001000300022Q00C7000200043Q0006FA0002001800013Q00049F012Q001800012Q00C7000200043Q00202F0102000200050006FA0002004200013Q00049F012Q004200010020E80003000200062Q0008010500053Q00122Q000600073Q00122Q000700086Q000500076Q00033Q00020006FA0003004200013Q00049F012Q004200012Q00C7000400033Q00202F0104000400090006FA0004004200013Q00049F012Q0042000100202F01040003000A000E90010B00420001000400049F012Q0042000100202F01040003000A002696000400420001000C00049F012Q004200010020E800040002000D2Q0008010600053Q00122Q0007000E3Q00122Q0008000F6Q000600086Q00043Q00020006FA0004003C00013Q00049F012Q003C00010020E800050004000D2Q0040010700053Q00122Q000800103Q00122Q000900116Q000700096Q00053Q000200062Q000500420001000100049F012Q004200012Q00C7000500064Q006F000600024Q004C0005000200020006EF000500420001000100049F012Q004200010030540003000A000C2Q00C7000300033Q00202F0103000300120006FA0003004A00013Q00049F012Q004A00012Q00C7000300074Q00C7000400033Q00202F0104000400132Q004C0003000200020006EF000300510001000100049F012Q005100012Q0042000400044Q004A000400084Q0042000400044Q004A000400093Q00049F012Q00E400012Q00C7000400033Q00202F0104000400140006FA0004005800013Q00049F012Q005800012Q00C7000400083Q0006EF000400590001000100049F012Q005900012Q0042000400044Q00C70005000A4Q00B4000600033Q00202Q0006000600154Q000700033Q00202Q0007000700164Q000800033Q00202Q0008000800174Q000900033Q00202Q0009000900184Q000A00033Q00202Q000A000A00194Q000B00033Q00202Q000B000B001A4Q000C00033Q00202Q000C000C001B4Q000D00033Q00202Q000D000D001C4Q000E00033Q00202Q000E000E001D4Q000F00046Q0005000F00024Q000500093Q00062Q0005007400013Q00049F012Q0074000100202F01060005001E0006EF000600750001000100049F012Q007500012Q0042000600064Q004A000600083Q0006FA000500E400013Q00049F012Q00E400012Q00C7000600033Q00202F01060006001F0006EF000600E40001000100049F012Q00E400012Q00C70006000B3Q00206301070005001E00202Q00080005002000202Q0009000500214Q000A00033Q00202Q000A000A00224Q000B00033Q00202Q000B000B00234Q000C00033Q00202Q000C000C00244Q000D00033Q00202Q000D000D00254Q000E00033Q00202Q000E000E00264Q000F00033Q00202Q000F000F002700202Q000F000F00284Q0006000F00024Q000700033Q00202Q0007000700294Q000800053Q00122Q0009002A3Q00122Q000A002B6Q0008000A000200062Q000700BA0001000800049F012Q00BA00010012090007002C3Q00202F01070007002D00202F01080001002C00202F01080008002E2Q006F000900064Q00840007000900022Q00C7000800033Q00202F01080008002F00262C000800A20001003000049F012Q00A2000100102B0001002C000700049F012Q00E40001001209000800313Q00202F010800080032001209000900313Q00202F0109000900330006DA000A00A900013Q00049F012Q00A9000100123D010A00344Q008C000A000A4Q004B000B00033Q00202Q000B000B002F00102Q000B0035000B4Q000A000A000B4Q00090002000200102Q00090030000900122Q000A00363Q00122Q000B00306Q0008000B000200202Q00090001002C00202Q0009000900374Q000B00076Q000C00086Q0009000C000200102Q0001002C000900044Q00E400012Q00C7000700033Q00200D0107000700294Q000800053Q00122Q000900383Q00122Q000A00396Q0008000A000200062Q000700E40001000800049F012Q00E400010012090007003A3Q0012030008003B6Q0007000200024Q000800053Q00122Q0009003C3Q00122Q000A003D6Q0008000A000200062Q000700E40001000800049F012Q00E400010020E800070001003E2Q006F000900064Q006C0007000900080006FA000800E400013Q00049F012Q00E400012Q00C70009000C3Q00202100090009003F4Q00090002000200202Q000A0007004000202Q000B000900404Q000A000A000B00202Q000B0007004100202Q000C000900414Q000B000B000C00122Q000C00313Q00202Q000C000C00424Q000D00033Q00202Q000D000D002F00202Q000D000D004300122Q000E00306Q000C000E000200122Q000D003B6Q000E000A000C4Q000F000B000C4Q000D000F00012Q00C7000400033Q00202F0104000400440006FA000400ED00013Q00049F012Q00ED00012Q00C70004000D4Q007401056Q00960104000200062Q004A0006000E3Q00049F012Q00EF00012Q0042000400044Q004A0004000E4Q00C7000400093Q0006EF000400F30001000100049F012Q00F300012Q00C70004000E3Q0006FA000400F800013Q00049F012Q00F8000100202F01050004001E0006EF000500F90001000100049F012Q00F900012Q0042000500054Q00C70006000C3Q00202A01060006003F4Q00060002000200122Q000700453Q00202Q00070007004600062Q0007000B2Q01000100049F012Q000B2Q01001209000700453Q00202F0107000700470006EF0007000B2Q01000100049F012Q000B2Q012Q00C70007000C3Q00205D01070007004800122Q000800493Q00202Q00080008004800202Q00080008004A00062Q000700142Q01000800049F012Q00142Q0100202F01070001004B0012670008004C3Q00202Q00080008004D00202Q00090007004000202Q00090009004E00202Q000A0007004100202Q000A000A004E4Q0008000A00024Q000600084Q00C70007000F4Q00C7000800033Q00202F01080008004F2Q00680007000700080006EF0007001C2Q01000100049F012Q001C2Q012Q00C70007000F3Q00202F0107000700502Q00C7000800103Q0006FA000800332Q013Q00049F012Q00332Q012Q00C7000800104Q00C7000900033Q00202F0109000900520006FA000900262Q013Q00049F012Q00262Q012Q00C7000900033Q00202F01090009001200102B0008005100092Q00C7000800103Q00202F0108000800510006FA000800332Q013Q00049F012Q00332Q012Q00C7000800103Q00102B0008002E00062Q00C7000800104Q00C7000900033Q00202F01090009001500102B0008005300092Q00C7000800103Q00102B0008005400072Q00C7000800113Q0006FA0008004C2Q013Q00049F012Q004C2Q012Q00C7000800114Q00C7000900033Q00202F0109000900550006FA0009003D2Q013Q00049F012Q003D2Q012Q00C7000900033Q00202F01090009004400102B0008005100092Q00C7000800113Q00202F0108000800510006FA0008004C2Q013Q00049F012Q004C2Q012Q00C7000800113Q0010EA0008002E00064Q000800116Q000900033Q00202Q00090009005600102Q0008005300094Q000800116Q0009000F3Q00202Q00090009005700102Q0008005400092Q00C7000800123Q0006FA000800822Q013Q00049F012Q00822Q012Q00C7000800033Q00202F0108000800580006FA000800802Q013Q00049F012Q00802Q010006FA000400802Q013Q00049F012Q00802Q0100202F0108000400210006FA000800802Q013Q00049F012Q00802Q012Q00C70008000B3Q00203B00090004001E00202Q000A0004002000202Q000B000400214Q000C00033Q00202Q000C000C00224Q000D00033Q00202Q000D000D00234Q000E00033Q00202Q000E000E00244Q000F00033Q00202Q000F000F00254Q001000033Q00202Q0010001000264Q001100033Q00202Q00110011002700202Q0011001100284Q00080011000200202Q00090001003E4Q000B00086Q0009000B000A00062Q000A007D2Q013Q00049F012Q007D2Q012Q00C7000B00123Q001035010B005900064Q000B00123Q00122Q000C004C3Q00202Q000C000C004D00202Q000D0009004000202Q000E000900414Q000C000E000200102Q000B005A000C4Q000B00123Q00102Q000B005400074Q000B00123Q00302Q000B0051005B00044Q00822Q012Q00C7000B00123Q003054000B0051005C00049F012Q00822Q012Q00C7000800123Q00305400080051005C2Q00C7000800133Q0006FA000800B82Q013Q00049F012Q00B82Q012Q00C7000800033Q00202F01080008005D0006FA000800B62Q013Q00049F012Q00B62Q010006FA000400B62Q013Q00049F012Q00B62Q0100202F0108000400210006FA000800B62Q013Q00049F012Q00B62Q012Q00C70008000B3Q00203B00090004001E00202Q000A0004002000202Q000B000400214Q000C00033Q00202Q000C000C00224Q000D00033Q00202Q000D000D00234Q000E00033Q00202Q000E000E00244Q000F00033Q00202Q000F000F00254Q001000033Q00202Q0010001000264Q001100033Q00202Q00110011002700202Q0011001100284Q00080011000200202Q00090001003E4Q000B00086Q0009000B000A00062Q000A00B32Q013Q00049F012Q00B32Q012Q00C7000B00133Q001230010C004C3Q00202Q000C000C004D00202Q000D0009004000202Q000E000900414Q000C000E000200102Q000B002E000C4Q000B00136Q000C000F3Q00202Q000C000C005700102Q000B0054000C4Q000B00133Q00302Q000B0051005B00044Q00B82Q012Q00C7000B00133Q003054000B0051005C00049F012Q00B82Q012Q00C7000800133Q00305400080051005C000630000800C02Q01000200049F012Q00C02Q010020E800080002000D2Q0008010A00053Q00122Q000B005E3Q00122Q000C005F6Q000A000C6Q00083Q0002001209000900604Q00AD010A00143Q00202Q000A000A00614Q000A000B6Q00093Q000B00044Q00E604012Q00C7000E00043Q0006CB000D00E60401000E00049F012Q00E604012Q00C7000E00154Q006F000F000D3Q0006CB000D00CE2Q01000500049F012Q00CE2Q012Q006D00106Q0074011000014Q0070010E001000014Q000E00166Q000E000E000D4Q000F00033Q00202Q000F000F006200062Q000F00D92Q013Q00049F012Q00D92Q012Q00C7000F00173Q0006EF000F00DF2Q01000100049F012Q00DF2Q010006FA000E00E604013Q00049F012Q00E604012Q00C7000F00184Q006F0010000E4Q00D4000F0002000100049F012Q00E6040100202F010F000D0005000630001000E82Q01000F00049F012Q00E82Q010020E80010000F00062Q0008011200053Q00122Q001300633Q00122Q001400646Q001200146Q00103Q0002000630001100F02Q01000F00049F012Q00F02Q010020E80011000F000D2Q0008011300053Q00122Q001400653Q00122Q001500666Q001300156Q00113Q0002000630001200F82Q01000F00049F012Q00F82Q010020E80012000F000D2Q0008011400053Q00122Q001500673Q00122Q001600686Q001400166Q00123Q00020006FA000F00FF2Q013Q00049F012Q00FF2Q012Q00C7001300064Q006F0014000F4Q004C0013000200020006EF00132Q000201000100049F013Q0002012Q007401136Q00C7001400194Q006F0015000D4Q004C0014000200020006300015001A0201000F00049F012Q001A02010006300015001A0201001000049F012Q001A02010006300015001A0201001100049F012Q001A020100202F011500100069000E90010B00180201001500049F012Q001802012Q00C7001500033Q00202F01150015006A0006EF001500120201000100049F012Q001202010006EF001300180201000100049F012Q001802012Q00C7001500033Q00202F01150015006B0006FA0015001902013Q00049F012Q001902012Q00AF011500143Q00049F012Q001A02012Q006D00156Q0074011500013Q0006FA0015002402013Q00049F012Q002402010006FA0008002402013Q00049F012Q0024020100202F01160011002E00202F01170008002E2Q001901160016001700202F01160016006C0006EF0016002F0201000100049F012Q002F02010006FA0015002D02013Q00049F012Q002D020100202F01160011002E00202F01170001002C00202F01170017002E2Q001901160016001700202F01160016006C0006EF0016002F0201000100049F012Q002F0201001209001600313Q00202F01160016006D0006FA0015003502013Q00049F012Q003502012Q00C7001700033Q00202F01170017006E0006650117003B0201001600049F012Q003B02010006FA000E00E604013Q00049F012Q00E604012Q00C7001700184Q006F0018000E4Q00D400170002000100049F012Q00E604010006FA0012004002013Q00049F012Q0040020100202F01170012002E0006EF001700410201000100049F012Q0041020100202F01170011002E0012090018006F3Q00205E01180018004D00122Q0019000B3Q00122Q001A00703Q00122Q001B000B6Q0018001B00024Q00170017001800202Q00180011002E00122Q0019006F3Q00202Q00190019004D00122Q001A000B3Q00122Q001B00713Q00122Q001C000B6Q0019001C00024Q00180018001900202Q00190001003E4Q001B00176Q0019001B001A00202Q001B0001003E4Q001D00186Q001B001D001C00202Q001D0001003E00202Q001F0011002E4Q001D001F001E00062Q001E005E02013Q00049F012Q005E020100202F011F001D0072000EBF000B00640201001F00049F012Q006402010006FA000E00E604013Q00049F012Q00E604012Q00C7001F00184Q006F0020000E4Q00D4001F0002000100049F012Q00E604010006EF000E006A0201000100049F012Q006A02012Q00C7001F001A4Q006F0020000D4Q004C001F000200022Q006F000E001F3Q001209001F00313Q0020D6001F001F004200122Q002000313Q00202Q00200020007300202Q0021001B004100202Q0022001900414Q0021002100224Q00200002000200122Q002100746Q001F0021000200202Q0020001F007500202Q0021001D004000202Q00220020004E4Q00210021002200202Q00220019004100062Q001A007F0201000100049F012Q007F02010006FA001C007F02013Q00049F012Q007F020100202F0123001B00412Q001901220023001F2Q00C70023000F3Q00202F01230023005000069F000D00860201000500049F012Q008602012Q00C70024000F3Q00202F01230024005700049F012Q008F02010006FA0013008B02013Q00049F012Q008B02012Q00C70024000F3Q00202F01230024007600049F012Q008F02010006FA0014008F02013Q00049F012Q008F02012Q00C70024000F3Q00202F0123002400772Q00C7002400033Q00202F0124002400780006FA0024009502013Q00049F012Q009502012Q00C7002400033Q00202F0124002400792Q00C7002500033Q00202F0125002500780006FA0025009C02013Q00049F012Q009C02012Q00C7002500033Q00202F0125002500792Q00AF012500253Q00202F0126000E007A0006FA002600B102013Q00049F012Q00B1020100202F0126000E007A00101600260051002500202Q0026000E007A00122Q0027004C3Q00202Q00270027004D4Q002800216Q002900226Q00270029000200102Q0026002E002700202Q0026000E007A00122Q0027004C3Q00202Q00270027004D4Q002800206Q0029001F6Q00270029000200102Q0026007B002700202F0126000E007A00102B00260054002300202F0126000E007C0006FA002600C402013Q00049F012Q00C4020100202F0126000E007C00101600260051002500202Q0026000E007C00122Q0027004C3Q00202Q00270027004D4Q002800216Q002900226Q00270029000200102Q0026002E002700202Q0026000E007C00122Q0027004C3Q00202Q00270027004D4Q002800206Q0029001F6Q00270029000200102Q0026007B0027001209002600313Q0020E200260026004200202Q00270020007D00122Q0028007E6Q00260028000200062Q0024006B03013Q00049F012Q006B030100202F0127000E007F0012090028004C3Q00202F01280028004D2Q006F002900214Q006F002A00224Q00840028002A000200102B00270059002800202F0127000E007F0012090028004C3Q00202F01280028004D3Q000129002100262Q006F002A00224Q00840028002A000200102B0027005A002800202F0127000E00800012090028004C3Q00202F01280028004D2Q006F002900214Q006F002A00224Q00840028002A000200103F01270059002800202Q0027000E008000122Q0028004C3Q00202Q00280028004D4Q002900216Q002A002200264Q0028002A000200102Q0027005A002800202Q0027000E008100122Q0028004C3Q00202F01280028004D3Q000129002100202Q006F002A00224Q00840028002A000200102600270059002800202Q0027000E008100122Q0028004C3Q00202Q00280028004D4Q0029002100204Q0029002900264Q002A00226Q0028002A000200102Q0027005A002800202Q0027000E00820012090028004C3Q00206A01280028004D4Q0029002100204Q002A00226Q0028002A000200102Q00270059002800202Q0027000E008200122Q0028004C3Q00202Q00280028004D4Q0029002100204Q002A002200262Q00840028002A000200103F0127005A002800202Q0027000E008300122Q0028004C3Q00202Q00280028004D4Q002900216Q002A0022001F4Q0028002A000200102Q00270059002800202Q0027000E008300122Q0028004C3Q00202F01280028004D2Q00450029002100264Q002A0022001F4Q0028002A000200102Q0027005A002800202Q0027000E008400122Q0028004C3Q00202Q00280028004D4Q002900216Q002A0022001F4Q0028002A000200102B00270059002800202F0127000E00840012090028004C3Q00202F01280028004D2Q006F002900214Q0043012A0022001F4Q002A002A00264Q0028002A000200102Q0027005A002800202Q0027000E008500122Q0028004C3Q00202Q00280028004D4Q0029002100204Q002A0022001F4Q0028002A000200102Q00270059002800202Q0027000E008500122Q0028004C3Q00202Q00280028004D4Q0029002100204Q0029002900264Q002A0022001F4Q0028002A000200102Q0027005A002800202Q0027000E008600122Q0028004C3Q00202Q00280028004D4Q0029002100204Q002A0022001F4Q0028002A000200102Q00270059002800202Q0027000E008600122Q0028004C3Q00202Q00280028004D4Q0029002100204Q002A0022001F4Q002A002A00264Q0028002A000200102Q0027005A002800122Q002700606Q002800076Q002900053Q00122Q002A00873Q00122Q002B00886Q0029002B00024Q002A00053Q00122Q002B00893Q00122Q002C008A6Q002A002C00024Q002B00053Q00122Q002C008B3Q00122Q002D008C6Q002B002D00024Q002C00053Q00122Q002D008D3Q00122Q002E008E6Q002C002E00024Q002D00053Q00122Q002E008F3Q00122Q002F00906Q002D002F00024Q002E00053Q00122Q002F00913Q00122Q003000926Q002E003000024Q002F00053Q00122Q003000933Q00122Q003100946Q002F003100024Q003000053Q00122Q003100953Q00122Q003200966Q003000326Q00283Q00012Q009601270002002900049F012Q006803012Q0068002C000E002B00102B002C005400232Q0068002C000E002B003054002C0051005B000653002700640301000200049F012Q0064030100049F012Q00970301001209002700604Q008F002800076Q002900053Q00122Q002A00973Q00122Q002B00986Q0029002B00024Q002A00053Q00122Q002B00993Q00122Q002C009A6Q002A002C00024Q002B00053Q00122Q002C009B3Q00122Q002D009C6Q002B002D00024Q002C00053Q00122Q002D009D3Q00122Q002E009E6Q002C002E00024Q002D00053Q00122Q002E009F3Q00122Q002F00A06Q002D002F00024Q002E00053Q00122Q002F00A13Q00122Q003000A26Q002E003000024Q002F00053Q00122Q003000A33Q00122Q003100A46Q002F003100024Q003000053Q00122Q003100A53Q00122Q003200A66Q003000326Q00283Q00012Q009601270002002900049F012Q009503012Q0068002C000E002B0006FA002C009503013Q00049F012Q009503012Q0068002C000E002B003054002C0051005C000653002700900301000200049F012Q00900301001209002700313Q00204000270027003200202Q00280010006900122Q002900313Q00202Q00290029004200202Q002A001000A700122Q002B00306Q0029002B00024Q00280028002900122Q0029000B3Q00122Q002A00306Q0027002A000200122Q002800313Q00202Q0028002800424Q0029001F002700122Q002A00306Q0028002A000200202Q0029000E00A800062Q002900E603013Q00049F012Q00E6030100202F0129000E00A90006FA002900E603013Q00049F012Q00E6030100202F0129000E00A82Q00C7002A00033Q00202F012A002A00AA00102B00290051002A00202F0129000E00A92Q0078012A00033Q00202Q002A002A00AA00102Q00290051002A4Q002900033Q00202Q0029002900AA00062Q002900E603013Q00049F012Q00E6030100202F0129000E00A80012BC002A004C3Q00202Q002A002A004D00202Q002B002100AB00202Q002C002200304Q002A002C000200102Q0029002E002A00202Q0029000E00A800122Q002A004C3Q00202Q002A002A004D00122Q002B00AC3Q002004012C001F00AD2Q005B002A002C000200102Q0029007B002A00202Q0029000E00A900122Q002A004C3Q00202Q002A002A004D00202Q002B0021007E4Q002C001F00284Q002C0022002C4Q002A002C000200102Q0029002E002A00202F0129000E00A90012A1012A004C3Q00202Q002A002A004D00122Q002B00AD6Q002C00286Q002A002C000200102Q0029007B002A00202Q0029000E00A900122Q002A00AE3Q00202Q002A002A00AF00122Q002B00313Q00202F012B002B00B00010B2002C0030002700202Q002C002C00B14Q002B0002000200122Q002C00313Q00202Q002C002C00B000202Q002D002700B24Q002C0002000200122Q002D00B36Q002A002D000200102Q00290054002A2Q00C70029001B4Q003A012A000F6Q00290002000200122Q002A00313Q00202Q002A002A003200202Q002B002900B400122Q002C000B3Q00122Q002D00306Q002A002D000200202Q002B000E00B500062Q002B002704013Q00049F012Q0027040100202F012B000E00B60006FA002B002704013Q00049F012Q002704012Q00C7002B00033Q00202F012B002B00B70006FA002B00FD03013Q00049F012Q00FD0301000EBF000B00FC0301002900049F012Q00FC03012Q006D002B6Q0074012B00013Q00202F012C000E00B500102B002C0051002B00202F012C000E00B600102B002C0051002B0006FA002B002704013Q00049F012Q00270401001209002C00313Q00208D002C002C00424Q002D001F002A00122Q002E00306Q002C002E000200202Q002D000E00B500122Q002E004C3Q00202Q002E002E004D4Q002F0021002000202Q002F002F00AD00202Q0030002200302Q0084002E003000020010AC002D002E002E00202Q002D000E00B500122Q002E004C3Q00202Q002E002E004D00122Q002F00AC3Q00202Q0030001F00AD4Q002E0030000200102Q002D007B002E00202Q002D000E00B600122Q002E004C3Q00202F012E002E004D2Q0011002F0021002000202Q002F002F00B84Q0030001F002C4Q0030002200304Q002E0030000200102Q002D002E002E00202Q002D000E00B600122Q002E004C3Q00202Q002E002E004D00122Q002F00AD4Q006F0030002C4Q0084002E0030000200102B002D007B002E00202F012B000E00B90006FA002B004104013Q00049F012Q0041040100202F012B000E00B92Q0078012C00033Q00202Q002C002C00BA00102Q002B0051002C4Q002B00033Q00202Q002B002B00BA00062Q002B004104013Q00049F012Q0041040100202F012B000E00B900202F012C000D00BC0006EF002C00370401000100049F012Q0037040100202F012C000D00BD00102B002B00BB002C002005002B000E00B900122Q002C004C3Q00202Q002C002C004D00202Q002D001D004000202Q002E0022000C4Q002C002E000200102Q002B002E002C00202Q002B000E00B900102Q002B0054002300202F012B000E00BE0006FA002B007F04013Q00049F012Q007F04012Q0012002B6Q00C7002C00033Q00202F012C002C00BF0006FA002C005204013Q00049F012Q005204012Q00C7002C001C4Q006F002D000F4Q004C002C000200020006FA002C005204013Q00049F012Q005204012Q008E012D002B3Q002004012D002D003000202F012E002C00BD2Q00D2002B002D002E2Q00C7002C00033Q00202F012C002C00C00006FA002C006404013Q00049F012Q006404012Q008E012C002B3Q0020F5002C002C003000122Q002D00C13Q00202Q002D002D00C24Q002E00053Q00122Q002F00C33Q00122Q003000C46Q002E0030000200122Q002F00313Q00202Q002F002F00B04Q003000166Q002F00306Q002D3Q00024Q002B002C002D2Q008E012C002B3Q000E90010B007D0401002C00049F012Q007D040100202F012C000E00BE00120E002D00C53Q00202Q002D002D00C64Q002E002B3Q00122Q002F00C76Q002D002F000200102Q002C00BB002D00202Q002C000E00BE00122Q002D004C3Q00202Q002D002D004D00202Q002E001D00404Q002F0022001F00202Q002F002F00AD4Q002D002F000200102Q002C002E002D00202Q002C000E00BE4Q002D000F3Q00202Q002D002D00C800102Q002C0054002D00202Q002C000E00BE00302Q002C0051005B00044Q007F040100202F012C000E00BE003054002C0051005C00202F012B000E00C90006FA002B00C904013Q00049F012Q00C904012Q0012002B5Q0006FA0013008C04013Q00049F012Q008C04012Q008E012C002B3Q002076012C002C00304Q002D00053Q00122Q002E00CA3Q00122Q002F00CB6Q002D002F00024Q002B002C002D2Q00C7002C001D4Q006F002D000F4Q004C002C000200020006FA002C009804013Q00049F012Q009804012Q008E012C002B3Q002076012C002C00304Q002D00053Q00122Q002E00CC3Q00122Q002F00CD6Q002D002F00024Q002B002C002D0006FA001400A104013Q00049F012Q00A104012Q008E012C002B3Q002076012C002C00304Q002D00053Q00122Q002E00CE3Q00122Q002F00CF6Q002D002F00024Q002B002C002D2Q00C7002C00033Q00202F012C002C00D00006FA002C00C704013Q00049F012Q00C704012Q008E012C002B3Q000E90010B00C70401002C00049F012Q00C7040100202F012C000E00C9001255002D00D13Q00122Q002E00C53Q00202Q002E002E00C64Q002F002B3Q00122Q003000D26Q002E0030000200122Q002F00D36Q002D002D002F00102Q002C00BB002D00202Q002C000E00C900122Q002D004C3Q00202Q002D002D004D00202Q002E001D00404Q002F0022001F00202Q002F002F00D44Q002D002F000200102Q002C002E002D00202Q002C000E00C900062Q001300C104013Q00049F012Q00C104012Q00C7002D000F3Q00202F012D002D00760006EF002D00C30401000100049F012Q00C304012Q00C7002D000F3Q00202F012D002D005700102B002C0054002D00202F012C000E00C9003054002C0051005B00049F012Q00C9040100202F012C000E00C9003054002C0051005C00202F012B000E00D50006FA002B00E604013Q00049F012Q00E6040100202F012B000E00D52Q0078012C00033Q00202Q002C002C00D600102Q002B0051002C4Q002B00033Q00202Q002B002B00D600062Q002B00E604013Q00049F012Q00E6040100202F012B0001004B00202F012C000E00D5001209002D004C3Q00202F012D002D004D00202F012E002B0040002044012E002E004E00202F012F002B00412Q0084002D002F000200102B002C0059002D00202F012C000E00D5001209002D004C3Q00202F012D002D004D00202F012E001D00403Q00012F0022001F2Q0084002D002F000200102B002C005A002D00202F012C000E00D500102B002C00540023000653000900C62Q01000200049F012Q00C62Q012Q001B012Q00017Q008E3Q00030A3Q0046752Q6C627269676874030A3Q004272696768746E652Q73029A5Q99014003093Q00436C6F636B54696D65026Q002C4003073Q00416D6269656E7403063Q00436F6C6F723303073Q0066726F6D524742025Q00A06440030E3Q004F7574642Q6F72416D6269656E74030D3Q00476C6F62616C536861646F7773010003053Q004E6F466F6703063Q00466F67456E64025Q006AF84003093Q00416E7469426C696E64030E3Q0046696E6446697273744368696C64030F3Q00B3DB2C0886CC0F0891DF253A8FCB2E03043Q0078E3BE5C2Q033Q00497341030A3Q001F500A69065ADFE73E4803083Q00825D3C7F1B433CB903073Q00456E61626C656403153Q0046696E6446697273744368696C644F66436C612Q7303093Q00783E3957E5515A5D3B03073Q001D2852582E8023030D3Q001644DD1332BB2940D11326AD3203063Q00D85B25B47D61030B3Q0015730CD35237450CD1563C03053Q003745167CA303073Q0056697369626C65030B3Q006FDB55FCDA4253E67DD65203083Q009418B33C88BF113003093Q0043686172616374657203103Q009A3FF4A1F8BD23FD92F9BD3EC9A1E4A603053Q0096D24A99C0030B3Q00C1C73C93507CB2E6CB2C9903073Q00D483A858EA151A03023Q006F7303053Q00636C6F636B03093Q00416E746953746F6D7003163Q00412Q73656D626C794C696E65617256656C6F6369747903073Q00566563746F723303043Q007A65726F03063Q00434672616D652Q033Q006E6577028Q00026Q0032C0030A3Q004175746F52656C6F6164026Q00E83F03043Q006479848303063Q00472514E9EC5803063Q00FF43BC1941E803083Q003CAD26D076208C2C03053Q0056616C7565030A3Q004669726553657276657203063Q007337EDDC21CB03063Q00AF215281B34003093Q004175746F53746F6D7002EC51B81E85EBD13F03093Q00CFFB24CE3FB9E7E13703063Q00D28E8F50AF5C2Q0103063Q00697061697273030A3Q00476574506C6179657273030A3Q008CF9E3C3ABDDFCD4AAE603043Q00A6D9899303103Q00CBB67FA7FF49EAA740A9FE52D3A260B203063Q002683C312C69103083Q00506F736974696F6E03093Q004D61676E6974756465026Q00224003053Q0060C235E62803063Q003433B65A8B5803083Q00436173684175726103043Q007479706503113Q0066697265636C69636B6465746563746F7203083Q00F0ACDEE457FFB6DE03053Q002396D9B087026Q00D03F03073Q00D057050365467203073Q001699306B6C172303043Q002A97B40A03083Q00896EE5DB7A1F1521030B3Q004765744368696C6472656E03083Q0038BC2B7E064A366A03083Q001E7ADD581B562B4403043Q004E616D6503093Q001527E583210CF9892803043Q00E658488B030D3Q00436173684175726152616E6765030D3Q0051B81F18082C5D66B1150F0C1A03073Q003812D4767B636803053Q007063612Q6C030E3Q005472692Q676572456E61626C6564030A3Q005472692Q6765724B6579025Q00408F40030E3Q005472692Q67657244656C61794D7303043Q003FE4F5DC03063Q00BE7E8998B3BF03103Q001B0A7DC4BE49260551C4A54C2C0D65C503063Q0020486212ABCA030B3Q0067657443616E53682Q6F7403083Q00029D3C77E30D873C03053Q009764E85214030D3Q0043752Q72656E7443616D65726103103Q005363722Q656E506F696E74546F52617903103Q004765744D6F7573654C6F636174696F6E03013Q005803013Q005903023Q005F47030F3Q004D6F62696C6553686966744C6F636B030D3Q004D6F626C6541696D696E67496E030D3Q004D6F7573654265686176696F7203043Q00456E756D030A3Q004C6F636B43656E7465722Q033Q00526179030A3Q004C2Q6F6B566563746F72030D3Q0052617963617374506172616D73030A3Q0046696C7465725479706503113Q005261796361737446696C7465725479706503073Q004578636C75646503073Q0056DEF8076DDCF203043Q00681FB996026Q00F03F031A3Q0046696C74657244657363656E64616E7473496E7374616E63657303073Q005261796361737403063Q004F726967696E03093Q00446972656374696F6E026Q00894003083Q00496E7374616E636503183Q0046696E644669727374416E636573746F724F66436C612Q7303053Q00F1B6F7F2EB03083Q00A0BCD9939787AC8003163Q00476574506C6179657246726F6D436861726163746572030F3Q005472692Q676572486561644F6E6C7903043Q0027D811F403063Q00A96FBD70905A03083Q00416374697661746503043Q007461736B03053Q0064656C617902B81E85EB51B89E3F0138023Q00C700015Q0006EF000100040001000100049F012Q000400012Q001B012Q00014Q00C7000100014Q000D00028Q0001000200014Q000100023Q00202Q00010001000100062Q0001002100013Q00049F012Q002100012Q00C7000100033Q0030540001000200032Q00C7000100033Q0030540001000400052Q00C7000100033Q001209000200073Q00202F01020002000800123D010300093Q00123D010400093Q00123D010500094Q008400020005000200102B0001000600022Q00C7000100033Q001209000200073Q00202F01020002000800123D010300093Q00123D010400093Q00123D010500094Q008400020005000200102B0001000A00022Q00C7000100033Q0030540001000B000C2Q00C7000100023Q00202F2Q010001000D0006FA0001002700013Q00049F012Q002700012Q00C7000100033Q0030540001000E000F2Q00C7000100023Q00202F2Q01000100100006FA0001006C00013Q00049F012Q006C00012Q00C7000100033Q00203A0001000100114Q000300043Q00122Q000400123Q00122Q000500136Q000300056Q00013Q000200062Q0001004000013Q00049F012Q004000010020E80002000100142Q0008010400043Q00122Q000500153Q00122Q000600166Q000400066Q00023Q00020006FA0002004000013Q00049F012Q0040000100202F0102000100170006FA0002004000013Q00049F012Q0040000100305400010017000C2Q00C7000200053Q0006FA0002004A00013Q00049F012Q004A00012Q00C7000200053Q0020070102000200184Q000400043Q00122Q000500193Q00122Q0006001A6Q000400066Q00023Q0002000630000300520001000200049F012Q005200010020E80003000200112Q0008010500043Q00122Q0006001B3Q00122Q0007001C6Q000500076Q00033Q00020006FA0003006C00013Q00049F012Q006C00010020E80004000300112Q0008010600043Q00122Q0007001D3Q00122Q0008001E6Q000600086Q00043Q00020006FA0004006000013Q00049F012Q0060000100202F01050004001F0006FA0005006000013Q00049F012Q006000010030540004001F000C0020E80005000300112Q0008010700043Q00122Q000800203Q00122Q000900216Q000700096Q00053Q00020006FA0005006C00013Q00049F012Q006C000100202F01060005001F0006FA0006006C00013Q00049F012Q006C00010030540005001F000C2Q00C7000100053Q0006FA0001007100013Q00049F012Q007100012Q00C7000100053Q00202F2Q0100010022000630000200790001000100049F012Q007900010020E80002000100112Q0008010400043Q00122Q000500233Q00122Q000600246Q000400066Q00023Q0002000630000300810001000100049F012Q008100010020E80003000100112Q0008010500043Q00122Q000600253Q00122Q000700266Q000500076Q00033Q0002001209000400273Q00201D0004000400284Q0004000100024Q000500023Q00202Q00050005002900062Q0005009B00013Q00049F012Q009B00010006FA0002009B00013Q00049F012Q009B00012Q00C7000500064Q006F000600014Q004C0005000200020006FA0005009B00013Q00049F012Q009B00010012090005002B3Q00209900050005002C00102Q0002002A000500202Q00050002002D00122Q0006002D3Q00202Q00060006002E00122Q0007002F3Q00122Q000800303Q00122Q0009002F6Q0006000900024Q00050005000600102Q0002002D00052Q00C7000500023Q00202F0105000500310006FA000500D000013Q00049F012Q00D000012Q00C7000500073Q0006FA000500D000013Q00049F012Q00D000010006FA000100D000013Q00049F012Q00D000012Q00C7000500084Q0019010500040005000E90013200D00001000500049F012Q00D000012Q00C7000500094Q006F000600014Q004C000500020002000630000600B30001000500049F012Q00B300010020E80006000500112Q0008010800043Q00122Q000900333Q00122Q000A00346Q0008000A6Q00063Q0002000630000700BB0001000300049F012Q00BB00010020E80007000300112Q0008010900043Q00122Q000A00353Q00122Q000B00366Q0009000B6Q00073Q00020006FA000500D000013Q00049F012Q00D000010006FA000600D000013Q00049F012Q00D0000100202F01080006003700262C000800D00001002F00049F012Q00D000010006FA000700C700013Q00049F012Q00C7000100202F010800070037002613010800D00001000C00049F012Q00D000012Q004A000400084Q0033010800073Q00202Q0008000800384Q000A00043Q00122Q000B00393Q00122Q000C003A6Q000A000C00024Q000B00056Q0008000B00012Q00C7000500023Q00202F01050005003B0006FA000500292Q013Q00049F012Q00292Q012Q00C7000500073Q0006FA000500292Q013Q00049F012Q00292Q010006FA000200292Q013Q00049F012Q00292Q010006FA000100292Q013Q00049F012Q00292Q012Q00C7000500064Q006F000600014Q004C0005000200020006EF000500292Q01000100049F012Q00292Q012Q00C70005000A4Q0019010500040005000E90013C00292Q01000500049F012Q00292Q01000630000500EC0001000300049F012Q00EC00010020E80005000300112Q0008010700043Q00122Q0008003D3Q00122Q0009003E6Q000700096Q00053Q00020006FA000500F100013Q00049F012Q00F1000100202F01060005003700266F010600292Q01003F00049F012Q00292Q01001209000600404Q00AD0107000B3Q00202Q0007000700414Q000700086Q00063Q000800044Q00272Q012Q00C7000B00053Q0006CB000A00272Q01000B00049F012Q00272Q0100202F010B000A00220006FA000B00272Q013Q00049F012Q00272Q0100202F010B000A0022002057010C000B00114Q000E00043Q00122Q000F00423Q00122Q001000436Q000E00106Q000C3Q000200062Q000C000C2Q01000100049F012Q000C2Q010020E8000C000B00112Q0008010E00043Q00122Q000F00443Q00122Q001000456Q000E00106Q000C3Q00020006FA000C00272Q013Q00049F012Q00272Q012Q00C7000D00064Q006F000E000B4Q004C000D000200020006FA000D00272Q013Q00049F012Q00272Q012Q00C7000D000C4Q006F000E000B4Q004C000D000200020006EF000D00272Q01000100049F012Q00272Q0100202F010D000C004600202F010E000200462Q0019010D000D000E00202F010D000D004700262C000D00272Q01004800049F012Q00272Q012Q004A0004000A4Q009C000D00073Q00202Q000D000D00384Q000F00043Q00122Q001000493Q00122Q0011004A6Q000F00116Q000D3Q000100044Q00292Q01000653000600F70001000200049F012Q00F700012Q00C7000500023Q00202F01050005004B0006FA000500792Q013Q00049F012Q00792Q010006FA000200792Q013Q00049F012Q00792Q010012090005004C3Q0012030006004D6Q0005000200024Q000600043Q00122Q0007004E3Q00122Q0008004F6Q00060008000200062Q000500792Q01000600049F012Q00792Q012Q00C70005000D4Q0019010500040005000E90015000792Q01000500049F012Q00792Q012Q00C70005000E3Q0020060105000500114Q000700043Q00122Q000800513Q00122Q000900526Q000700096Q00053Q000200062Q0006004B2Q01000500049F012Q004B2Q010020E80006000500112Q0008010800043Q00122Q000900533Q00122Q000A00546Q0008000A6Q00063Q00020006FA000600792Q013Q00049F012Q00792Q01001209000700403Q0020E80008000600552Q009C010800094Q003401073Q000900049F012Q00772Q010020E8000C000B00142Q0008010E00043Q00122Q000F00563Q00122Q001000576Q000E00106Q000C3Q00020006FA000C00772Q013Q00049F012Q00772Q0100202F010C000B00582Q0084010D00043Q00122Q000E00593Q00122Q000F005A6Q000D000F000200062Q000C00772Q01000D00049F012Q00772Q0100202F010C000B004600201A000D000200464Q000C000C000D00202Q000C000C00474Q000D00023Q00202Q000D000D005B00062Q000C00772Q01000D00049F012Q00772Q010020E8000C000B00182Q0008010E00043Q00122Q000F005C3Q00122Q0010005D6Q000E00106Q000C3Q00020006FA000C00772Q013Q00049F012Q00772Q012Q004A0004000D3Q001253010D005E3Q00122Q000E004D6Q000F000C6Q000D000F000100044Q00792Q01000653000700522Q01000200049F012Q00522Q012Q00C7000500023Q00202F01050005005F0006FA0005003702013Q00049F012Q003702010006FA0001003702013Q00049F012Q003702012Q00C70005000F4Q00C7000600023Q00202F0106000600602Q004C0005000200020006FA0005003702013Q00049F012Q003702012Q00C7000500104Q00CF00050004000500202Q0005000500614Q000600023Q00202Q00060006006200062Q000600370201000500049F012Q003702012Q00C7000500094Q006F000600014Q004C0005000200020006FA0005003602013Q00049F012Q003602010020E80006000500112Q0008010800043Q00122Q000900633Q00122Q000A00646Q0008000A6Q00063Q00020006FA0006003602013Q00049F012Q003602010020E80006000500112Q0008010800043Q00122Q000900653Q00122Q000A00666Q0008000A6Q00063Q00020006FA0006003602013Q00049F012Q003602012Q00C7000600113Q0006FA000600B42Q013Q00049F012Q00B42Q010012090006004C4Q000C000700113Q00202Q0007000700674Q0006000200024Q000700043Q00122Q000800683Q00122Q000900696Q00070009000200062Q000600B42Q01000700049F012Q00B42Q012Q00C7000600113Q00202F0106000600672Q006F000700014Q004C00060002000200049F012Q00B52Q012Q006D00066Q0074010600013Q0006FA0006003602013Q00049F012Q003602012Q00C70007000E3Q00202F01070007006A0006FA0007003602013Q00049F012Q003602010020E800080007006B2Q00A3010A00123Q00202Q000A000A006C4Q000A0002000200202Q000A000A006D4Q000B00123Q00202Q000B000B006C4Q000B0002000200202Q000B000B006E4Q0008000B000200122Q0009006F3Q00202Q00090009007000062Q000900D42Q01000100049F012Q00D42Q010012090009006F3Q00202F0109000900710006EF000900D42Q01000100049F012Q00D42Q012Q00C7000900123Q00205D01090009007200122Q000A00733Q00202Q000A000A007200202Q000A000A007400062Q000900DC2Q01000A00049F012Q00DC2Q01001209000900753Q0020BD00090009002E00202Q000A0007002D00202Q000A000A004600202Q000B0007002D00202Q000B000B00764Q0009000B00024Q000800093Q001209000900773Q00201800090009002E4Q00090001000200122Q000A00733Q00202Q000A000A007900202Q000A000A007A00102Q00090078000A4Q000A00016Q000B00016Q000A000100012Q00C7000B000E3Q00203A000B000B00114Q000D00043Q00122Q000E007B3Q00122Q000F007C6Q000D000F6Q000B3Q000200062Q000B00F22Q013Q00049F012Q00F22Q012Q008E010C000A3Q002004010C000C007D2Q00D2000A000C000B00102B0009007E000A2Q0097010C000E3Q00202Q000C000C007F00202Q000E0008008000202Q000F0008008100202Q000F000F00824Q001000096Q000C0010000200062Q000C003602013Q00049F012Q0036020100202F010D000C00830006FA000D003602013Q00049F012Q0036020100202F010D000C0083002006010D000D00844Q000F00043Q00122Q001000853Q00122Q001100866Q000F00116Q000D3Q000200062Q000E000C0201000D00049F012Q000C02012Q00C7000E000B3Q0020E8000E000E00872Q006F0010000D4Q0084000E001000020006FA000E003602013Q00049F012Q003602012Q00C7000F00053Q0006CB000E00360201000F00049F012Q003602012Q00C7000F00064Q006F0010000D4Q004C000F000200020006EF000F00360201000100049F012Q003602012Q00C7000F00134Q006F0010000D4Q004C000F000200020006EF000F00360201000100049F012Q003602012Q00C7000F00144Q006F0010000E4Q004C000F000200020006EF000F00360201000100049F012Q003602012Q00C7000F00023Q00202F010F000F00880006FA000F002C02013Q00049F012Q002C020100202F010F000C008300200D010F000F00584Q001000043Q00122Q001100893Q00122Q0012008A6Q00100012000200062Q000F00360201001000049F012Q003602012Q004A000400103Q0020FD000F0005008B4Q000F0002000100122Q000F008C3Q00202Q000F000F008D00122Q0010008E3Q00063D00113Q000100022Q006F3Q00054Q006F3Q00014Q001E000F001100012Q006801056Q001B012Q00013Q00013Q00023Q0003063Q00506172656E7403053Q007063612Q6C000D4Q00C77Q0006FA3Q000C00013Q00049F012Q000C00012Q00C77Q00202F014Q00012Q00C7000100013Q00069F3Q000C0001000100049F012Q000C00010012093Q00023Q00063D00013Q000100012Q00C78Q00D43Q000200012Q001B012Q00013Q00013Q00013Q00030A3Q004465616374697661746500044Q00C77Q0020E85Q00012Q00D43Q000200012Q001B012Q00017Q00073Q0003053Q007063612Q6C03063Q0069706169727303053Q007461626C6503053Q00636C65617203063Q0052656D6F766503053Q007061697273030D3Q0043752Q72656E7443616D65726100654Q00859Q009Q009Q003Q00019Q008Q00029Q008Q00038Q00048Q0001000100124Q00013Q00063D00013Q000100022Q00C73Q00054Q00C73Q00064Q00803Q000200016Q00078Q0001000100124Q00026Q000100088Q0002000200044Q001A0001001209000500013Q00063D00060001000100012Q006F3Q00044Q00D40005000200012Q006801035Q0006533Q00150001000200049F012Q001500010012093Q00033Q002079014Q00044Q000100088Q0002000100124Q00026Q000100098Q0002000200044Q002E00010006FA0004002D00013Q00049F012Q002D000100202F0105000400050006FA0005002D00013Q00049F012Q002D0001001209000500013Q00063D00060002000100012Q006F3Q00044Q00D40005000200012Q006801035Q0006533Q00240001000200049F012Q002400010012093Q00033Q00202F014Q00042Q00C7000100094Q00D43Q000200010012093Q00033Q00202F014Q00042Q00C70001000A4Q00D43Q000200010012093Q00033Q002079014Q00044Q0001000B8Q0002000100124Q00066Q0001000C8Q0002000200044Q004700010006FA0004004600013Q00049F012Q00460001001209000500013Q00063D00060003000100012Q006F3Q00044Q00D40005000200012Q006801035Q0006533Q00400001000200049F012Q004000010012093Q00033Q002029014Q00044Q0001000C8Q000200016Q000D3Q00064Q005600013Q00049F012Q005600010012093Q00013Q00063D00010004000100012Q00C73Q000D4Q00D43Q000200012Q00428Q004A3Q000D3Q0012093Q00013Q00063D00010005000100022Q00C73Q000E4Q00C73Q000F4Q00D43Q000200012Q00C73Q00103Q00202F014Q00070006FA3Q006400013Q00049F012Q006400010012093Q00013Q00063D00010006000100022Q00C73Q00104Q00C73Q00114Q00D43Q000200012Q001B012Q00013Q00073Q00013Q0003143Q00556E62696E6446726F6D52656E6465725374657000054Q001D016Q00206Q00014Q000200018Q000200016Q00017Q00013Q00030A3Q00446973636F2Q6E65637400044Q00C77Q0020E85Q00012Q00D43Q000200012Q001B012Q00017Q00013Q0003063Q0052656D6F766500044Q00C77Q0020E85Q00012Q00D43Q000200012Q001B012Q00017Q00013Q0003073Q0044657374726F7900044Q00C77Q0020E85Q00012Q00D43Q000200012Q001B012Q00017Q00013Q0003073Q0044657374726F7900044Q00C77Q0020E85Q00012Q00D43Q000200012Q001B012Q00017Q00073Q00030A3Q004272696768746E652Q7303093Q00436C6F636B54696D6503073Q00416D6269656E74030E3Q004F7574642Q6F72416D6269656E74030D3Q00476C6F62616C536861646F777303063Q00466F67456E6403083Q00466F675374617274001D4Q00C69Q00000100013Q00202Q00010001000100104Q000100019Q004Q000100013Q00202Q00010001000200104Q000200019Q004Q000100013Q00202Q00010001000300104Q000300019Q004Q000100013Q00202Q00010001000400104Q000400019Q004Q000100013Q00202Q00010001000500104Q000500019Q004Q000100013Q00202Q00010001000600104Q000600019Q004Q000100013Q00202Q00010001000700104Q000700016Q00017Q00023Q00030D3Q0043752Q72656E7443616D657261030B3Q004669656C644F665669657700054Q00C77Q00202F014Q00012Q00C7000100013Q00102B3Q000200012Q001B012Q00017Q00", GetFEnv(), ...);
