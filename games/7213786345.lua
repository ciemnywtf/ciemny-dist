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
												Stk[Inst[2]] = Stk[Inst[3]];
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
											elseif (Enum == 1) then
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
										elseif (Enum <= 3) then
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
											Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
										elseif (Enum > 4) then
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
											Stk[Inst[2]] = Inst[3];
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
									elseif (Enum <= 8) then
										if (Enum <= 6) then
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
										elseif (Enum == 7) then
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
											Stk[Inst[2]] = Upvalues[Inst[3]];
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
									elseif (Enum <= 10) then
										if (Enum == 9) then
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
										else
											Stk[Inst[2]] = Inst[3] ~= 0;
										end
									elseif (Enum == 11) then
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
								elseif (Enum <= 19) then
									if (Enum <= 15) then
										if (Enum <= 13) then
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
										elseif (Enum == 14) then
											if (Stk[Inst[2]] == Inst[4]) then
												VIP = VIP + 1;
											else
												VIP = Inst[3];
											end
										else
											Stk[Inst[2]] = Stk[Inst[3]] / Inst[4];
										end
									elseif (Enum <= 17) then
										if (Enum == 16) then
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
										end
									elseif (Enum == 18) then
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
								elseif (Enum <= 22) then
									if (Enum <= 20) then
										local A = Inst[2];
										local Results, Limit = _R(Stk[A]());
										Top = (Limit + A) - 1;
										local Edx = 0;
										for Idx = A, Top do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
									elseif (Enum == 21) then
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
								elseif (Enum <= 24) then
									if (Enum == 23) then
										local Edx;
										local Results;
										local A;
										A = Inst[2];
										Stk[A](Unpack(Stk, A + 1, Inst[3]));
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Inst[3];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = {};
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
									else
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
								elseif (Enum == 25) then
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
							elseif (Enum <= 39) then
								if (Enum <= 32) then
									if (Enum <= 29) then
										if (Enum <= 27) then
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
										elseif (Enum == 28) then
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
										end
									elseif (Enum <= 30) then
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
									elseif (Enum == 31) then
										Stk[Inst[2]]();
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
								elseif (Enum <= 35) then
									if (Enum <= 33) then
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
									elseif (Enum > 34) then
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
										Stk[Inst[2]] = Stk[Inst[3]] + Inst[4];
									end
								elseif (Enum <= 37) then
									if (Enum == 36) then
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
									end
								elseif (Enum > 38) then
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
								else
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
								end
							elseif (Enum <= 46) then
								if (Enum <= 42) then
									if (Enum <= 40) then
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
									elseif (Enum == 41) then
										Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									else
										local A = Inst[2];
										local Results = {Stk[A](Stk[A + 1])};
										local Edx = 0;
										for Idx = A, Inst[4] do
											Edx = Edx + 1;
											Stk[Idx] = Results[Edx];
										end
									end
								elseif (Enum <= 44) then
									if (Enum == 43) then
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
									end
								elseif (Enum > 45) then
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
							elseif (Enum <= 49) then
								if (Enum <= 47) then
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
								elseif (Enum == 48) then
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
							elseif (Enum <= 51) then
								if (Enum == 50) then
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
							elseif (Enum > 52) then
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
						elseif (Enum <= 80) then
							if (Enum <= 66) then
								if (Enum <= 59) then
									if (Enum <= 56) then
										if (Enum <= 54) then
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
										elseif (Enum > 55) then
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
										end
									elseif (Enum <= 57) then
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
									elseif (Enum == 58) then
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
									end
								elseif (Enum <= 62) then
									if (Enum <= 60) then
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
									elseif (Enum == 61) then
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
										local B;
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
									end
								elseif (Enum <= 64) then
									if (Enum == 63) then
										Stk[Inst[2]] = Env[Inst[3]];
									else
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
									end
								elseif (Enum == 65) then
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
									local A = Inst[2];
									local Results = {Stk[A](Unpack(Stk, A + 1, Top))};
									local Edx = 0;
									for Idx = A, Inst[4] do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
								end
							elseif (Enum <= 73) then
								if (Enum <= 69) then
									if (Enum <= 67) then
										if (Inst[2] < Stk[Inst[4]]) then
											VIP = VIP + 1;
										else
											VIP = Inst[3];
										end
									elseif (Enum > 68) then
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
								elseif (Enum <= 71) then
									if (Enum > 70) then
										local Results;
										local Edx;
										local Results, Limit;
										local B;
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
								elseif (Enum > 72) then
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
							elseif (Enum <= 76) then
								if (Enum <= 74) then
									Stk[Inst[2]] = Inst[3] - Stk[Inst[4]];
								elseif (Enum > 75) then
									local A = Inst[2];
									Stk[A] = Stk[A](Stk[A + 1]);
								else
									local A;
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
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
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
							elseif (Enum <= 78) then
								if (Enum > 77) then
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
							elseif (Enum == 79) then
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
								Stk[Inst[2]] = Stk[Inst[3]] / Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
							else
								local A;
								Stk[Inst[2]][Inst[3]] = Inst[4];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Inst[4];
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
								Stk[Inst[2]] = Upvalues[Inst[3]];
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
								Stk[Inst[2]] = Upvalues[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]][Inst[3]] = Inst[4];
							end
						elseif (Enum <= 93) then
							if (Enum <= 86) then
								if (Enum <= 83) then
									if (Enum <= 81) then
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
									elseif (Enum == 82) then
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
								elseif (Enum <= 84) then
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
								elseif (Enum == 85) then
									local K;
									local B;
									local A;
									Stk[Inst[2]] = Stk[Inst[3]];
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
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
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
									Stk[Inst[2]] = Upvalues[Inst[3]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
								else
									local A = Inst[2];
									do
										return Stk[A](Unpack(Stk, A + 1, Top));
									end
								end
							elseif (Enum <= 89) then
								if (Enum <= 87) then
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								elseif (Enum == 88) then
									Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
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
							elseif (Enum <= 91) then
								if (Enum == 90) then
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
							elseif (Enum > 92) then
								local A = Inst[2];
								Stk[A](Unpack(Stk, A + 1, Top));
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
						elseif (Enum <= 100) then
							if (Enum <= 96) then
								if (Enum <= 94) then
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
								elseif (Enum == 95) then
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
								end
							elseif (Enum <= 98) then
								if (Enum == 97) then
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
								end
							elseif (Enum == 99) then
								local A;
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
							else
								local A = Inst[2];
								local B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Inst[4]];
							end
						elseif (Enum <= 103) then
							if (Enum <= 101) then
								Stk[Inst[2]] = Inst[3] + Stk[Inst[4]];
							elseif (Enum > 102) then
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
							end
						elseif (Enum <= 105) then
							if (Enum == 104) then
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
						elseif (Enum > 106) then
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
						end
					elseif (Enum <= 161) then
						if (Enum <= 134) then
							if (Enum <= 120) then
								if (Enum <= 113) then
									if (Enum <= 110) then
										if (Enum <= 108) then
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
										elseif (Enum > 109) then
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
									elseif (Enum <= 111) then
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
									elseif (Enum > 112) then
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
									end
								elseif (Enum <= 116) then
									if (Enum <= 114) then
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
									elseif (Enum > 115) then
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
								elseif (Enum <= 118) then
									if (Enum > 117) then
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
								elseif (Enum > 119) then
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
								end
							elseif (Enum <= 127) then
								if (Enum <= 123) then
									if (Enum <= 121) then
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
									elseif (Enum == 122) then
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
										Upvalues[Inst[3]] = Stk[Inst[2]];
									end
								elseif (Enum <= 125) then
									if (Enum > 124) then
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
								elseif (Enum > 126) then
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
							elseif (Enum <= 130) then
								if (Enum <= 128) then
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
								elseif (Enum == 129) then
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
								else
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
								end
							elseif (Enum <= 132) then
								if (Enum > 131) then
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
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
								end
							elseif (Enum > 133) then
								local A = Inst[2];
								local T = Stk[A];
								local Offset = (Inst[4] - 1) * 50;
								for Idx = A + 1, Top do
									T[(Offset + Idx) - A] = Stk[Idx];
								end
							else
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
							end
						elseif (Enum <= 147) then
							if (Enum <= 140) then
								if (Enum <= 137) then
									if (Enum <= 135) then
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
									elseif (Enum == 136) then
										Stk[Inst[2]] = not Stk[Inst[3]];
									else
										local A = Inst[2];
										do
											return Unpack(Stk, A, Top);
										end
									end
								elseif (Enum <= 138) then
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
								elseif (Enum > 139) then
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
									Stk[Inst[2]] = -Stk[Inst[3]];
								end
							elseif (Enum <= 143) then
								if (Enum <= 141) then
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
								elseif (Enum > 142) then
									Stk[Inst[2]] = Stk[Inst[3]] - Inst[4];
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
							elseif (Enum <= 145) then
								if (Enum > 144) then
									local Edx;
									local Results, Limit;
									local A;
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
							elseif (Enum > 146) then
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
						elseif (Enum <= 154) then
							if (Enum <= 150) then
								if (Enum <= 148) then
									local A;
									Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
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
									if (Inst[2] < Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Enum > 149) then
									local A = Inst[2];
									local Results = {Stk[A]()};
									local Limit = Inst[4];
									local Edx = 0;
									for Idx = A, Limit do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
								else
									local A = Inst[2];
									Stk[A] = Stk[A]();
								end
							elseif (Enum <= 152) then
								if (Enum > 151) then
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
							elseif (Enum > 153) then
								local A = Inst[2];
								do
									return Unpack(Stk, A, A + Inst[3]);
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
						elseif (Enum <= 157) then
							if (Enum <= 155) then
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
							elseif (Enum == 156) then
								local A = Inst[2];
								local B = Stk[Inst[3]];
								Stk[A + 1] = B;
								Stk[A] = B[Stk[Inst[4]]];
							else
								Stk[Inst[2]] = {};
							end
						elseif (Enum <= 159) then
							if (Enum == 158) then
								Stk[Inst[2]] = Inst[3] / Stk[Inst[4]];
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
						elseif (Enum == 160) then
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
					elseif (Enum <= 188) then
						if (Enum <= 174) then
							if (Enum <= 167) then
								if (Enum <= 164) then
									if (Enum <= 162) then
										local Offset;
										local T;
										local Edx;
										local Results, Limit;
										local A;
										Stk[Inst[2]] = Inst[3];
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
									elseif (Enum > 163) then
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
								elseif (Enum <= 165) then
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
								elseif (Enum == 166) then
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
								else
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
								end
							elseif (Enum <= 170) then
								if (Enum <= 168) then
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
								elseif (Enum > 169) then
									local A = Inst[2];
									local Results, Limit = _R(Stk[A](Stk[A + 1]));
									Top = (Limit + A) - 1;
									local Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
								elseif Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							elseif (Enum <= 172) then
								if (Enum > 171) then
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
							elseif (Enum > 173) then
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
							else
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
							end
						elseif (Enum <= 181) then
							if (Enum <= 177) then
								if (Enum <= 175) then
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
								elseif (Enum == 176) then
									local B = Stk[Inst[4]];
									if not B then
										VIP = VIP + 1;
									else
										Stk[Inst[2]] = B;
										VIP = Inst[3];
									end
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
								end
							elseif (Enum <= 179) then
								if (Enum == 178) then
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
								else
									Stk[Inst[2]] = Inst[3];
								end
							elseif (Enum == 180) then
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
								VIP = VIP + 1;
								Inst = Instr[VIP];
								if Stk[Inst[2]] then
									VIP = VIP + 1;
								else
									VIP = Inst[3];
								end
							end
						elseif (Enum <= 184) then
							if (Enum <= 182) then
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
							elseif (Enum > 183) then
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
						elseif (Enum <= 186) then
							if (Enum > 185) then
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
							end
						elseif (Enum == 187) then
							local A = Inst[2];
							Stk[A] = Stk[A](Unpack(Stk, A + 1, Inst[3]));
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
					elseif (Enum <= 202) then
						if (Enum <= 195) then
							if (Enum <= 191) then
								if (Enum <= 189) then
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
								elseif (Enum > 190) then
									if (Inst[2] > Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								else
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
								end
							elseif (Enum <= 193) then
								if (Enum > 192) then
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
							elseif (Enum == 194) then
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
						elseif (Enum <= 198) then
							if (Enum <= 196) then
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
							elseif (Enum == 197) then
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
							end
						elseif (Enum <= 200) then
							if (Enum == 199) then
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
							else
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
							end
						elseif (Enum == 201) then
							if (Stk[Inst[2]] < Stk[Inst[4]]) then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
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
					elseif (Enum <= 209) then
						if (Enum <= 205) then
							if (Enum <= 203) then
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
							elseif (Enum > 204) then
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
							elseif (Stk[Inst[2]] > Stk[Inst[4]]) then
								VIP = VIP + 1;
							else
								VIP = VIP + Inst[3];
							end
						elseif (Enum <= 207) then
							if (Enum > 206) then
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
							end
						elseif (Enum > 208) then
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
					elseif (Enum <= 212) then
						if (Enum <= 210) then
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
						elseif (Enum > 211) then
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
					elseif (Enum <= 214) then
						if (Enum > 213) then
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
					elseif (Enum == 215) then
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
					end
				elseif (Enum <= 325) then
					if (Enum <= 270) then
						if (Enum <= 243) then
							if (Enum <= 229) then
								if (Enum <= 222) then
									if (Enum <= 219) then
										if (Enum <= 217) then
											local B;
											local A;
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
										elseif (Enum > 218) then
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
									elseif (Enum <= 220) then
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
									elseif (Enum == 221) then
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
								elseif (Enum <= 225) then
									if (Enum <= 223) then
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
									elseif (Enum > 224) then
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
								elseif (Enum <= 227) then
									if (Enum == 226) then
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
									end
								elseif (Enum > 228) then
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
									Stk[Inst[2]] = Stk[Inst[3]] % Inst[4];
								end
							elseif (Enum <= 236) then
								if (Enum <= 232) then
									if (Enum <= 230) then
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
									elseif (Enum > 231) then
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
										local A = Inst[2];
										local T = Stk[A];
										local Offset = (Inst[4] - 1) * 50;
										for Idx = A + 1, Inst[3] do
											T[(Offset + Idx) - A] = Stk[Idx];
										end
									end
								elseif (Enum <= 234) then
									if (Enum == 233) then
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
									elseif (Stk[Inst[2]] <= Inst[4]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Enum == 235) then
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
								end
							elseif (Enum <= 239) then
								if (Enum <= 237) then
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
								elseif (Enum > 238) then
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
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								end
							elseif (Enum <= 241) then
								if (Enum == 240) then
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
							elseif (Enum > 242) then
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
								local B = Stk[Inst[4]];
								if B then
									VIP = VIP + 1;
								else
									Stk[Inst[2]] = B;
									VIP = Inst[3];
								end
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
										local Edx;
										local Results, Limit;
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
										Stk[Inst[2]] = Upvalues[Inst[3]];
										VIP = VIP + 1;
										Inst = Instr[VIP];
										A = Inst[2];
										Stk[A] = Stk[A](Stk[A + 1]);
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Upvalues[Inst[3]];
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
										VIP = VIP + 1;
										Inst = Instr[VIP];
										Stk[Inst[2]] = Stk[Inst[3]];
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
										VIP = VIP + 1;
										Inst = Instr[VIP];
										do
											return;
										end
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
									VIP = VIP + 1;
									Inst = Instr[VIP];
									if not Stk[Inst[2]] then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Enum > 248) then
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
									Stk[Inst[2]] = Upvalues[Inst[3]];
								end
							elseif (Enum <= 252) then
								if (Enum <= 250) then
									local A = Inst[2];
									do
										return Stk[A], Stk[A + 1];
									end
								elseif (Enum > 251) then
									Stk[Inst[2]] = #Stk[Inst[3]];
								else
									local A = Inst[2];
									local Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Inst[3])));
									Top = (Limit + A) - 1;
									local Edx = 0;
									for Idx = A, Top do
										Edx = Edx + 1;
										Stk[Idx] = Results[Edx];
									end
								end
							elseif (Enum <= 254) then
								if (Enum == 253) then
									local A = Inst[2];
									Top = (A + Varargsz) - 1;
									for Idx = A, Top do
										local VA = Vararg[Idx - A];
										Stk[Idx] = VA;
									end
								else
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
								end
							elseif (Enum > 255) then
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
						elseif (Enum <= 263) then
							if (Enum <= 259) then
								if (Enum <= 257) then
									Stk[Inst[2]] = Stk[Inst[3]] - Stk[Inst[4]];
								elseif (Enum > 258) then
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
								else
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3] ~= 0;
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
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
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
								else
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
								end
							elseif (Enum > 262) then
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
							else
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
							end
						elseif (Enum <= 266) then
							if (Enum <= 264) then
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
							elseif (Enum > 265) then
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
							end
						elseif (Enum <= 268) then
							if (Enum == 267) then
								if (Inst[2] < Stk[Inst[4]]) then
									VIP = Inst[3];
								else
									VIP = VIP + 1;
								end
							else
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
							end
						elseif (Enum > 269) then
							if (Stk[Inst[2]] ~= Stk[Inst[4]]) then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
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
					elseif (Enum <= 297) then
						if (Enum <= 283) then
							if (Enum <= 276) then
								if (Enum <= 273) then
									if (Enum <= 271) then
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
									elseif (Enum == 272) then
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
								elseif (Enum <= 274) then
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
								elseif (Enum > 275) then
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
							elseif (Enum <= 279) then
								if (Enum <= 277) then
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
								elseif (Enum == 278) then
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
								end
							elseif (Enum <= 281) then
								if (Enum > 280) then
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
							elseif (Enum > 282) then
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
									if (Stk[Inst[2]] == Stk[Inst[4]]) then
										VIP = VIP + 1;
									else
										VIP = Inst[3];
									end
								elseif (Enum > 285) then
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
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								else
									local B = Inst[3];
									local K = Stk[B];
									for Idx = B + 1, Inst[4] do
										K = K .. Stk[Idx];
									end
									Stk[Inst[2]] = K;
								end
							elseif (Enum == 289) then
								local A = Inst[2];
								local T = Stk[A];
								local B = Inst[3];
								for Idx = 1, B do
									T[Idx] = Stk[A + Idx];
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
								Stk[Inst[2]][Stk[Inst[3]]] = Stk[Inst[4]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Stk[Inst[3]];
							end
						elseif (Enum <= 293) then
							if (Enum <= 291) then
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
							elseif (Enum == 292) then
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
							else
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
							end
						elseif (Enum <= 295) then
							if (Enum > 294) then
								for Idx = Inst[2], Inst[3] do
									Stk[Idx] = nil;
								end
							else
								Stk[Inst[2]] = Inst[3] ~= 0;
								VIP = VIP + 1;
							end
						elseif (Enum > 296) then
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
							VIP = VIP + 1;
							Inst = Instr[VIP];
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
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Stk[Inst[3]][Inst[4]];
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
							Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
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
					elseif (Enum <= 311) then
						if (Enum <= 304) then
							if (Enum <= 300) then
								if (Enum <= 298) then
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
								elseif (Enum == 299) then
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
								else
									Stk[Inst[2]] = Stk[Inst[3]] * Inst[4];
								end
							elseif (Enum <= 302) then
								if (Enum > 301) then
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
									B = Stk[Inst[4]];
									if B then
										VIP = VIP + 1;
									else
										Stk[Inst[2]] = B;
										VIP = Inst[3];
									end
								end
							elseif (Enum == 303) then
								Stk[Inst[2]] = Stk[Inst[3]] * Stk[Inst[4]];
							else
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
							end
						elseif (Enum <= 307) then
							if (Enum <= 305) then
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
							elseif (Enum == 306) then
								local A = Inst[2];
								local Results, Limit = _R(Stk[A](Unpack(Stk, A + 1, Top)));
								Top = (Limit + A) - 1;
								local Edx = 0;
								for Idx = A, Top do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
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
						elseif (Enum <= 309) then
							if (Enum == 308) then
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
								Stk[Inst[2]] = Inst[3];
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
						elseif (Enum == 310) then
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
						else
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
						end
					elseif (Enum <= 318) then
						if (Enum <= 314) then
							if (Enum <= 312) then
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
							elseif (Enum == 313) then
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
						elseif (Enum <= 316) then
							if (Enum == 315) then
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
						elseif (Enum == 317) then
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
						else
							local A;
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
						end
					elseif (Enum <= 321) then
						if (Enum <= 319) then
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
						elseif (Enum > 320) then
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
					elseif (Enum <= 323) then
						if (Enum == 322) then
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
							do
								return;
							end
						end
					elseif (Enum > 324) then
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
				elseif (Enum <= 379) then
					if (Enum <= 352) then
						if (Enum <= 338) then
							if (Enum <= 331) then
								if (Enum <= 328) then
									if (Enum <= 326) then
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
									elseif (Enum == 327) then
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
										Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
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
									end
								elseif (Enum <= 329) then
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
								elseif (Enum > 330) then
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
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Inst[3];
									VIP = VIP + 1;
									Inst = Instr[VIP];
									Stk[Inst[2]] = Stk[Inst[3]][Stk[Inst[4]]];
								end
							elseif (Enum <= 334) then
								if (Enum <= 332) then
									local A;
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
								elseif (Enum > 333) then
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
								else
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
								end
							elseif (Enum <= 336) then
								if (Enum > 335) then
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
								end
							elseif (Enum == 337) then
								Stk[Inst[2]] = Stk[Inst[3]] / Stk[Inst[4]];
							else
								Stk[Inst[2]][Inst[3]] = Inst[4];
							end
						elseif (Enum <= 345) then
							if (Enum <= 341) then
								if (Enum <= 339) then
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
								elseif (Enum == 340) then
									Stk[Inst[2]][Stk[Inst[3]]] = Inst[4];
								else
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
								end
							elseif (Enum <= 343) then
								if (Enum == 342) then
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
							elseif (Enum > 344) then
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
							elseif (Stk[Inst[2]] < Inst[4]) then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						elseif (Enum <= 348) then
							if (Enum <= 346) then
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
							elseif (Enum > 347) then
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
								Stk[Inst[2]] = Stk[Inst[3]];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							end
						elseif (Enum <= 350) then
							if (Enum > 349) then
								Stk[Inst[2]] = Wrap(Proto[Inst[3]], nil, Env);
							else
								Stk[Inst[2]] = Stk[Inst[3]] % Stk[Inst[4]];
							end
						elseif (Enum > 351) then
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
							if not Stk[Inst[2]] then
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
							B = Stk[Inst[4]];
							if B then
								VIP = VIP + 1;
							else
								Stk[Inst[2]] = B;
								VIP = Inst[3];
							end
						end
					elseif (Enum <= 365) then
						if (Enum <= 358) then
							if (Enum <= 355) then
								if (Enum <= 353) then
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
								elseif (Enum == 354) then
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
								end
							elseif (Enum <= 356) then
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
							elseif (Enum > 357) then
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
							end
						elseif (Enum <= 361) then
							if (Enum <= 359) then
								local A;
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
							elseif (Enum > 360) then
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
						elseif (Enum <= 363) then
							if (Enum == 362) then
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
						elseif (Enum > 364) then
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
					elseif (Enum <= 372) then
						if (Enum <= 368) then
							if (Enum <= 366) then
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
							elseif (Enum > 367) then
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
								Stk[Inst[2]] = Inst[3];
								VIP = VIP + 1;
								Inst = Instr[VIP];
								Stk[Inst[2]] = Inst[3];
							else
								local A = Inst[2];
								local Results = {Stk[A](Unpack(Stk, A + 1, Inst[3]))};
								local Edx = 0;
								for Idx = A, Inst[4] do
									Edx = Edx + 1;
									Stk[Idx] = Results[Edx];
								end
							end
						elseif (Enum <= 370) then
							if (Enum > 369) then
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
						elseif (Enum == 371) then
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
					elseif (Enum <= 375) then
						if (Enum <= 373) then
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
						elseif (Enum == 374) then
							VIP = Inst[3];
						else
							local A = Inst[2];
							Stk[A](Stk[A + 1]);
						end
					elseif (Enum <= 377) then
						if (Enum > 376) then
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
							local A;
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
						end
					elseif (Enum > 378) then
						Stk[Inst[2]] = Stk[Inst[3]] + Stk[Inst[4]];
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
					end
				elseif (Enum <= 406) then
					if (Enum <= 392) then
						if (Enum <= 385) then
							if (Enum <= 382) then
								if (Enum <= 380) then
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
								elseif (Enum == 381) then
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
							elseif (Enum <= 383) then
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
							elseif (Enum > 384) then
								local Offset;
								local T;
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
								T = Stk[A];
								Offset = (Inst[4] - 1) * 50;
								for Idx = A + 1, Top do
									T[(Offset + Idx) - A] = Stk[Idx];
								end
							else
								local A;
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
							end
						elseif (Enum <= 388) then
							if (Enum <= 386) then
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
							elseif (Enum == 387) then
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
									if (Mvm[1] == 394) then
										Indexes[Idx - 1] = {Stk,Mvm[3]};
									else
										Indexes[Idx - 1] = {Upvalues,Mvm[3]};
									end
									Lupvals[#Lupvals + 1] = Indexes;
								end
								Stk[Inst[2]] = Wrap(NewProto, NewUvals, Env);
							end
						elseif (Enum <= 390) then
							if (Enum > 389) then
								local A = Inst[2];
								Stk[A] = Stk[A](Unpack(Stk, A + 1, Top));
							else
								do
									return Stk[Inst[2]];
								end
							end
						elseif (Enum > 391) then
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
					elseif (Enum <= 399) then
						if (Enum <= 395) then
							if (Enum <= 393) then
								local A;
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
							elseif (Enum > 394) then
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
								Stk[Inst[2]] = Stk[Inst[3]];
							end
						elseif (Enum <= 397) then
							if (Enum == 396) then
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
							end
						elseif (Enum == 398) then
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
					elseif (Enum <= 402) then
						if (Enum <= 400) then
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
						elseif (Enum > 401) then
							local A = Inst[2];
							Stk[A](Unpack(Stk, A + 1, Inst[3]));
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
					elseif (Enum <= 404) then
						if (Enum > 403) then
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
					elseif (Enum > 405) then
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
						local A = Inst[2];
						do
							return Stk[A](Unpack(Stk, A + 1, Inst[3]));
						end
					end
				elseif (Enum <= 420) then
					if (Enum <= 413) then
						if (Enum <= 409) then
							if (Enum <= 407) then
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
							elseif (Enum > 408) then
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
							end
						elseif (Enum <= 411) then
							if (Enum > 410) then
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
						elseif (Enum > 412) then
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
							if Stk[Inst[2]] then
								VIP = VIP + 1;
							else
								VIP = Inst[3];
							end
						end
					elseif (Enum <= 416) then
						if (Enum <= 414) then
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
						elseif (Enum == 415) then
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
						elseif (Stk[Inst[2]] <= Stk[Inst[4]]) then
							VIP = VIP + 1;
						else
							VIP = Inst[3];
						end
					elseif (Enum <= 418) then
						if (Enum == 417) then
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
						end
					elseif (Enum == 419) then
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
						local A = Inst[2];
						local B = Inst[3];
						for Idx = A, B do
							Stk[Idx] = Vararg[Idx - A];
						end
					end
				elseif (Enum <= 427) then
					if (Enum <= 423) then
						if (Enum <= 421) then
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
						elseif (Enum > 422) then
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
							A = Inst[2];
							Stk[A](Unpack(Stk, A + 1, Inst[3]));
							VIP = VIP + 1;
							Inst = Instr[VIP];
							Stk[Inst[2]] = Env[Inst[3]];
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
					elseif (Enum <= 425) then
						if (Enum == 424) then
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
						elseif (Stk[Inst[2]] ~= Inst[4]) then
							VIP = VIP + 1;
						else
							VIP = Inst[3];
						end
					elseif (Enum == 426) then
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
					end
				elseif (Enum <= 430) then
					if (Enum <= 428) then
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
					elseif (Enum == 429) then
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
					end
				elseif (Enum <= 432) then
					if (Enum == 431) then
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
					end
				elseif (Enum > 433) then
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
					Stk[Inst[2]][Inst[3]] = Stk[Inst[4]];
				end
				VIP = VIP + 1;
			end
		end;
	end
	return Wrap(Deserialize(), {}, vmenv)(...);
end
return VMCall("LOL!21042Q0003063Q00737472696E6703043Q006368617203043Q00627974652Q033Q0073756203053Q0062697433322Q033Q0062697403043Q0062786F7203053Q007461626C6503063Q00636F6E63617403063Q00696E7365727403043Q007479706503073Q0067657467656E7603083Q00D7D6D526F2B2C81003083Q007EB1A3BB4586DBA7030C3Q005F4369656D6E79487562554903023Q005F47030C3Q004369656D6E79436F7265554903053Q007063612Q6C03063Q0027A35B1FB22103073Q002654D72976DC46028Q00030A3Q006C6F6164737472696E6703053Q004417201EFB03053Q009E3076427203083Q009B083115569AD28F03073Q009BCB44705613C5022Q00904E9ADFFA4103073Q0061FC1BD97F51C103083Q009826BD569C201885023Q00FDDE0DCE4103083Q00DF718079DA7E8B6303043Q00269C37C703163Q00AB7479251D6DC547A9757327174BF945AF33763B1C7A03083Q0023C81D1C4873149A03093Q00318AF3E0B90500359A03073Q005479DFB1BFED4C03073Q009F578988355F3403083Q00A1DB36A9C05A305003043Q0067616D65030A3Q004765745365727669636503073Q00794E013C4C501303043Q004529226003113Q008EC6C7060B28BDD7D20E313FB3D1D60D0703063Q004BDCA3B76A62030A3Q0030AF8504DC10AC8234DC03053Q00B962DAEB5703103Q00FE2F22F4F7A4DB2933D5DBB8DD3524E303063Q00CAAB5C4786BE03093Q001ECE3E833AD12D8B2C03043Q00E849A14C03083Q0097D045550AB2D74503053Q007EDBB9223D030B3Q0024DA4A624D72E1F105CD5B03083Q00876CAE3E121E179303053Q0085FD2BDF0B03083Q00A7D6894AAB78CE53030B3Q004C6F63616C506C6179657203083Q004765744D6F75736503093Q0043726561746548756203083Q002017B42E2917B42E03043Q004B6776D903073Q00E355303CB611C303063Q007EA7341074D903093Q00EF2F2D858711F3DA3A03073Q009CA84E40E0D47903093Q004855425F5449544C4503073Q0031EBB7DD0EE1AB03043Q00AE678EC52Q033Q0007660F03073Q009836483F58453E03093Q00E0CBE95BD8C1C559CD03043Q003CB4A48E03043Q00456E756D03073Q004B6579436F6465030C3Q005269676874436F6E74726F6C03073Q007F4B0C0726E01703073Q0072383E6549478D030C3Q009BE0DEC9B6F0F3D1BA2QCECD03043Q00A4D889BB030D3Q00F6EF22B1A9EC0FFBE827BBB2FB03073Q006BB28651D2C69E030A3Q00335C97E1F21D3CDBC3F303053Q00CA586EE2A6030E3Q0046696E6446697273744368696C6403093Q00EE0E8BF9EFD50A8CE303053Q00AAA36FE297030E3Q002335BF375A320F043EB12C47382703073Q00497150D2582E57030E3Q00B329C01DF3840AD81CE49525C21C03053Q0087E14CAD72030A3Q0066C538F90A46CE39D90003053Q006427AC55BC010003073Q008C71B4AD3CA97D03053Q0053CD18D9E0030B3Q00C5C4C038F4C48D11E92QC603043Q005D86A5AD03063Q009FFBCCE93FD703083Q001EDE92A1A25AAED2030A3Q00D7477702F1637F1FF64B03043Q006A852E1003073Q0079297ECC5B524C03063Q00203840139C3A03043Q0072CDE45203073Q00E03AA885363A92030A3Q00785F46DC7C94B70A4B4203083Q006B39362B9D15E6E7030A3Q00F78406F0ABE8C0C9981E03073Q00AFBBEB7195D9BC03093Q001DA68C7FF7707B37B603073Q00185CCFE12C83192Q0103063Q006ADAB56A344B03063Q001D2BB3D82C7B026Q00644003093Q009CD02D7FB0D62F58B503043Q002CDDB940026Q001C40030A3Q0020EE452Q7219C3414C6703053Q00136187283F025Q00908A40030C3Q008F553E0C2E3DA27F3B3E2C3A03063Q0051CE3C535B4F030B3Q006FA2DD5B28CD42B64B80FF03083Q00C42ECBB0124FA32D03103Q00992B733723F5E0AA27590C25F9EDBD2603073Q008FD8421E7E449B030D3Q008BC100E2C2ADD8F3AFEB1FCED203083Q0081CAA86DABA5C3B7030B3Q0003513AF1D91AE9305D11FE03073Q0086423857B8BE74030A3Q001D38048B0BEE253C3F2503083Q00555C5169DB798B41030F3Q00DCA6444A4CD6F3B4605779DBF4B04403063Q00BF9DD330251C030D3Q00FE0AE0130AD611F32F39DE13F103053Q005ABF7F947C026Q005940030F3Q0055862002798B1E057D8327146CAA3D03043Q007718E74E025Q00405F40030C3Q00B028B645D056149000AA4ED903073Q0071E24DC52ABC20030D3Q001B03E0BA7A24F1A6351AE2B02803043Q00D55A7694030D3Q00713BB946625D28A753596B2DA003053Q002D3B4ED436026Q002840030C3Q002457918C833A9EE40257858E03083Q00907036E3EBE64ECD030A3Q00803C1DFDD65E97211CE803063Q003BD3486F9CB0026Q002440030B3Q007D93F12C4882D03D4B82E703043Q004D2EE783026Q001840030D3Q00895DBA45B440934EBB56BA45BE03043Q0020DA34D603093Q007D1E3DADFFA463757803083Q003A2E7751C891D025025Q00806140030A3Q0018853CA9A7A9062A9E2403073Q00564BEC50CCC9DD03043Q005A44768103063Q00EB122117E59E030F3Q0063B3CDBE5EAEE9B24499C9BA5EB9C403043Q00DB30DAA1030D3Q00D778704CD55BD0F6747840D85B03073Q008084111C29BB2F030F3Q00323B0A3F531505073651223A03395603053Q003D6152665A030E3Q009F27A74EC943370EA221B94EEC7803083Q0069CC4ECB2BA7377E03103Q0096A32F1B1D10EE56ABA5311B3016C24603083Q0031C5CA437E7364A7030E3Q000452D32C8E42773055D03B85707803073Q003E573BBF49E036030E3Q00D310F3CEE007E8ECE903F8C5E20603043Q00A987629A030A3Q00FF652D53FA36DAE0723D03073Q00A8AB1744349D5303073Q00D874F3B904219303073Q00E7941195CD454D030E3Q00B4B5CEFC50FA9283C2F756E6ADB403063Q009FE0C7A79B37025Q00804640030F3Q00C3E135D5F0F62EFA2QF238FDF9FF2503043Q00B297935C030C3Q00AFF54D3F0169748DFF40371603073Q001AEC9D2C52722C030A3Q000926D456390AD04B3E2603043Q003B4A4EB5030B3Q0004DD4D5BAA36FE546EBC3503053Q00D345B12Q3A030E3Q0094ED78F8FAE8B8E976E72QC4B3E003063Q00ABD785199589030C3Q00C4C637F7F670B302C2DA37ED03083Q002281A8529A8F509C03123Q00A6BA32065B688089BE100444419BABB33E0E03073Q00E9E5D2536B282E03073Q00E2503BDB16CE4C03053Q0065A12252B603153Q00CB0558F3C8CD973AE40457FBF8ED8E21FA2358F3DE03083Q004E886D399EBB82E203053Q000937F0E53B03043Q00915E5F9903113Q00DEC515D85D91F4C118E15CB6F3DE24D65A03063Q00D79DAD74B52E03143Q0016BC8AFFC91AA19FFED33BB1BFE0DB3BA7BBF1CE03053Q00BA55D4EB9203143Q00E18917F32AC651C5891AF73EE64CF68004F93CFA03073Q0038A2E1769E598E030A3Q007916D08A2CD95E09C5AB03063Q00B83C65A0CF4203063Q0014916C9E3E9A03043Q00DC51E21C03093Q0036C692D8E5D51DD09003063Q00A773B5E29B8A03073Q00C731F7727A7CC303073Q00A68242873C1B11030C3Q006159DE5D354546DA7D12455803053Q0050242AAE15030B3Q006B03275B5C1D38686C112503043Q001A2E705703093Q009C30BB43BABE55BBB703083Q00D4D943CB142QDF25030B3Q009F9EB8F6B39EBCD3B48EAD03043Q00B2DAEDC803093Q0093A6F6E3A2B4F2C5A503043Q00B0D6D586030A3Q00D1BEA6E0BA575AF1BFA503073Q003994CDD6B4C836030A3Q0037EE2519770AD93C276203053Q0016729D5554025Q00C09240030E3Q00E1D803F755F9BFEFC51CC756F3AC03073Q00C8A4AB73A43D96030D3Q009BE7136C84B0FB1140A0ACF11403053Q00E3DE946325030A4Q005A5DE1D83A5F74D9CF03053Q0099532Q3296030D3Q006E7E7C0B40A2415878673A5C9D03073Q002D3D16137C13CB030D3Q00E01E1AF41B638AC91D1AD32D4603073Q00D9A1726D956210030C3Q002128376B8F7A13303475B27103063Q00147240581CDC030B3Q000209DDA3C8C2B83525DDA003073Q00DD5161B2D498B0030F3Q00ECEE10DD35FBC412F715DFC91CF61F03053Q007AAD877D9B03073Q00A7D309B42C3EC603073Q00A8E4A160D95F5103123Q00E8D822592143FDFE187F205BD4C3005D225203063Q0037BBB14E3C4F03043Q000AC153EF03073Q00E04DAE3F8B26AF03093Q00A22Q6E088D4D542B8003043Q004EE42138030D3Q00E851842C95CF7DBB179CFE7DA603053Q00E5AE1ED263025Q00405540030A3Q003DF88A5DEF2F301CE59203073Q00597B8DE6318D5D03053Q00DD7ED0031703063Q002A9311966C7003093Q002EA83976C5E406A82903063Q00886FC64D1F87030C3Q00211CB442B2E934A80F2F886003083Q00C96269C736DD847703093Q009A0D8E2410348A963A03073Q00CCD96CE3416255025Q00805640030C3Q006DD3F0E028E550C2F7E929C403063Q00A03EA395854C03093Q00E1A10124F0C6A5082B03053Q00A3B6C06D4F026Q004740030C3Q00192703D2FA112801C2F9312203053Q0095544660A003083Q0015070EFF372D08F403043Q008D58666D03013Q0056030A3Q009E52C962150E45C4B65703083Q00A1D333AA107A5D35030A3Q00DDA2AB0DF5AFB024FEAA03043Q00489BCED203063Q0060764D25365F03053Q0053261A346E03013Q005803083Q007E1B3E754812224203043Q0026387747025Q00C0524003073Q00DAE15EFC305BE303063Q0036938F38B64503043Q00F489F05903053Q00BFB6E19F2903063Q00051D2B59829703073Q00A24B724835EBE7030C3Q00AD3250EB600E832B40ED440C03063Q0062EC5C248233030A3Q00850C18B577ADB93FA51D03083Q0050C4796CDA25C8D503093Q0021661670781A850D6303073Q00EA6013621F2B6E03093Q00271146CE9F66840B0F03073Q00EB667F32A7CC1203083Q0073A0E62B653B42A003063Q004E30C1954324030D3Q00131F931060250C812A403E198503053Q0021507EE078030D3Q00CEA40CC757CFA006C757E9BA1003053Q003C8CC863A403073Q00A6FA102F8381FF03053Q00C2E794644603073Q00655EC8AEE5C74803063Q00A8262CA1C39603063Q00436F6C6F723303073Q0066726F6D524742025Q00606D40025Q0040504003043Q00A3E5837803083Q0076E09CE2165088D6025Q00E06A40025Q00E06F4003043Q006EE7548503043Q00E0228E39026Q006E4003043Q00F9A8C9D903083Q006EBEC7A5BD13913D026Q00694003063Q00ECE278E48ED303063Q00A7BA8B1788EB025Q00E0654003053Q002DBD81191F03043Q006D7AD5E8025Q00A06E40025Q00406F4003043Q00CDE5A72703043Q00508E97C2025Q00805140025Q0020674003023Q0028E903043Q002C63A617025Q00206240026Q00494003073Q005FE5203B20AB7203063Q00C41C9749565303043Q00D01A281E03083Q001693634970E2387803043Q00947CEFF003053Q00EDD815829503043Q00A541535B03073Q003EE22E2Q3FD0A903063Q00D3105A8F1A1903083Q003E857935E37F6D4F03053Q00271C3BE1D303073Q00C270745295B6CE030B3Q001AA9411DD2E34E15A74F1303073Q006E59C82C78A08203093Q0086CC5E55460A1A44A603083Q002DCBA32B26232A5B030A3Q00E08CDB2B93845BC796D903073Q0034B2E5BC43E7C903073Q000D445610D6503703073Q004341213064973C03013Q004503013Q005103013Q004303063Q00FEEBB9D9EACC03053Q0093BF87CEB803013Q005A03013Q004603063Q00A524B1C0C14003073Q00D2E448C6A1B83303043Q001E4CF21403063Q00AE5629937013030A3Q006E109D0E373B1EB9480F03083Q00CB3B60ED6B456F7103103Q000C03A1E03FFFDE2024A3EE25C0D6360203073Q00B74476CC81519003073Q002DA17FF70E911A03063Q00E26ECD10846B03043Q00D8C2EDDC03053Q00218BA380B9030A3Q007B5713DB456C0BCC445703043Q00BE373864030C3Q007AAA3A0A3FECE453BD101B1403073Q009336CF5C7E7383030D3Q003F38327519520226306F217B0A03063Q001E6D51551D6D030D3Q00DE6440B976ECF9EC7E58A033CC03073Q009C9F1134D656BE03163Q009EE0AEB5BAE62QB2AFE3FDF48FE1A9B5E3C3B2BFA5A603043Q00DCCE8FDD030C3Q00B47C3A57EEC9DE897E2403C103073Q00B2E61D4D77B8AC030B3Q00D4B21D1A6EEBDAB03E146703063Q009895DE6A7B1703083Q00F225F54FA0D923F203053Q00D5BD469623030C3Q006A5B710556153B486C47711F03043Q00682F3514030B3Q0090438D15B84F80438D13AE03063Q006FC32CE17CDC03063Q00F043017FBFA303063Q00CBB8266013CB03073Q000B72704FCC366403053Q00AE5913192103043Q0001135F4B03073Q006B4F72322E97E703043Q001BA7BB2203083Q00A059C6D549EA59D703023Q006B5703053Q00A52811D49E03063Q00434672616D652Q033Q006E6577025Q00D07BC0026Q003740025Q00C071C003043Q00CBD8053603053Q004685B9685303113Q0023504A6AFA0C4A546A8131554C23C5080C03053Q00A96425244A03023Q0023A103043Q003060E7C2025Q00207E40026Q004840025Q007083C003043Q00E65B032803083Q00E3A83A6E4D79B8CF03133Q005C29B10082D37EB53B749B4FA6D579AC7730F603083Q00C51B5CDF20D1BB1103023Q00207903043Q009B633FA3025Q002882C0026Q002040026Q0087C003043Q00ACD0AC8803063Q00E4E2B1C1EDD9031A3Q001CB924EE799D26E23DA52EA615A22EE926F06BD324B82AEA38F903043Q008654D04303023Q00308A03043Q003C73CCE6025Q00308DC0026Q003CC0025Q00D0814003043Q00C93BE67503043Q0010875A8B03183Q007C7D013B03797D507D133E0E756A597B1473067771406D4F03073Q0018341466532E3403023Q00E70903053Q006FA44F4144025Q001070C0026Q003640025Q00C054C003043Q00E8D88EDB03063Q008AA6B9E3BE4E030A3Q00ED7DD73212020BC67BD703073Q0079AB14A557324303023Q00E51E03063Q0062A658D956D9025Q00C05640025Q009074C003043Q00D8F7740403063Q00BC2Q961961E6030E3Q00EA86530B0FE89ABA4B0318E4D58703063Q008DBAE93F626C03023Q00D2CC03053Q0045918A4CD6025Q008070C0026Q005CC003043Q005ECE848C03063Q007610AF2QE9DF03083Q00A38B26ABE79F7C8703073Q001DEBE455DB8EEB03023Q001EF203083Q00325DB4DABD172E47025Q00405A40025Q00507EC003043Q00F0A5564903073Q0028BEC43B2C24BC030C3Q00144AD3B0BA5B04284BD9A7E903073Q006D5C25BCD49A1D03023Q0027C903063Q003A648FC4A351026Q0053C0025Q00E083C003043Q0034432EA603083Q006E7A2243C35F298503063Q0056B04843D87A03053Q00B615D13B2A03023Q00947103063Q00DED737A57D41026Q008BC0025Q002062C003133Q0017F9CF1DFA8CC04F28D8D317B2E0FF4723C3FB03083Q002A4CB1A67A92A18D030C3Q009EAC0CDC7C36849808C16B4B03063Q0016C5EA65AE19030E3Q001619A0D87FBADAC60C26A8D3649203083Q00E64D54C5BC16CFB7030A3Q00C226C3EA83ADE630EB2903083Q00559974A69CECC19003123Q00F5B20D88D605B2EF41A5E112E4C140BEEB3D03063Q0060C4802DD38403123Q000EA9744AD0A3B195178C694DD7A3F4EB12B003083Q00B855ED1B3FB2CFD4031A3Q00590149642C561C5D045C447D094B1B5A04193A7848780452076403043Q003F68396903113Q0030B3A5471F8EA74507B4AC4B1F80B14A3603043Q00246BE7C403193Q000FE5E2BC69B4A19354B6A38B6EBDAD935AA0ACC77CB8AF886003043Q00E73DD5C203073Q00329F347505A80003043Q001369CD5D030E3Q00FC48E5B336AF04DBC11EA405D1BC03053Q005FC968BEE103053Q0094E7ECE99203043Q00AECFABA1030E3Q00BFAE5DB3C3FBC0D94DD2F5DAE2C303063Q00B78D9E6D939803053Q001728D32B1103043Q006C4C6986030D3Q00B295F1DAEFDEE2F1C0C3E6CA8C03053Q00AE8BA5D18103083Q009897E7C0C10F754503083Q0018C3D382A1A66310030F3Q001043D2085617410FEC6C721B4B0CD403063Q00762663894C33030B3Q00C600091B0734F12906193403063Q00409D4665726903123Q0016E89CC51C49A6B3EF1F43A3E7C21D4DA79A03053Q007020C8C783030E3Q00176349AAC4AE2D221071B9D0A01F03073Q00424C303CD8A3CB030B3Q0081B470FC4B8E09BB9572CE03073Q0044DAE619933FAE03093Q0096095B45B5A62F5D7103053Q00D6CD4A332C03073Q00C17CEBE66DFB7103053Q00179A2C829C03073Q0044726177696E6703053Q0005A7AFA23303063Q007371C6CDCE5603083Q009144FB488056EA5B03043Q003AE4379E03083Q00B29CDE2D28A43ABA03073Q0055D4E9B04E5CCD030A3Q00684A81E5424C86E7594B03043Q00822A38E8030A3Q004272696768746E652Q7303093Q00C9B92BE04B0BE3B82103063Q005F8AD544832003093Q00436C6F636B54696D6503073Q000B25A34A73243C03053Q00164A48C12303073Q00416D6269656E74030E3Q00036CF05C2376F679217BED5D226D03043Q00384C1984030E3Q004F7574642Q6F72416D6269656E74030D3Q0079CDA424CE52F2A327CB51D6B803053Q00AF3EA1CB46030D3Q00476C6F62616C536861646F777303063Q001AD2C4363B3803053Q00555CBDA37303063Q00466F67456E6403083Q000FA3370B3DAD222C03043Q005849CC5003083Q00466F675374617274030D3Q0043752Q72656E7443616D657261030B3Q004669656C644F665669657703083Q00496E7374616E636503063Q00088C1C422CC803063Q00BA4EE370264903043Q004E616D6503113Q00DF5EF8585D63D856D55A5C7EDF5FFC584003063Q001A9C379D353303063Q00506172656E74030D3Q0052617963617374506172616D73030A3Q0046696C7465725479706503113Q005261796361737446696C7465725479706503073Q004578636C756465030B3Q0049676E6F7265576174657203063Q000BA8D67F122603083Q004248C1A41C7E435103063Q00C425BA5B2A7303063Q0016874CC8384603043Q00A139F62103063Q0081ED5098443D03063Q0072A116F0101203073Q003831C864937C7703093Q00546869636B6E652Q73026Q00F83F03083Q004E756D5369646573026Q00504003063Q0046692Q6C6564026Q00F03F026Q00324003063Q00526164697573026Q00104003093Q0043726561746554616203063Q009427B97F8BA103053Q00E4D54ED41D03013Q004103073Q00B145A510EA8B5F03053Q008BE72CD66503083Q00F4E0105B1DB43F0203083Q0076B98F663E70D15103013Q004D030D3Q002Q7F24E4A4015C7E1C5D20F5A603083Q00583C104986C5757C03103Q004372656174654D6F64756C654361726403043Q007EEBF5CD03053Q0021308A98A803173Q00531F3D53CE23325E1350CC3260177017811A7D0323548803063Q005712765031A103043Q00681BC9A303053Q00D02C7EBAC003373Q00C417ABC900F4895EE51FA0CF17E8C041F95AB0D415FFC247F91DE4D11DE8C10EE40EADC51FE5895AF608A3C300BC8F0EF113A8D211EEDA03083Q002E977AC4A6749CA903093Q00CDEC55292QECF9451203053Q009B858D267A03093Q000C24A555467EA90A2403073Q00C5454ACC212F1F030A3Q0041696D456E61626C656403093Q00DF41798FF1415D82F403043Q00E7902F3A03083Q0097C0CA741639CA3D03083Q0059D2B8BA15785DAF030E3Q00412Q6444726F70646F776E526F7703083Q00905A71955435B55603063Q005AD1331CB51903073Q00F1725AAE94D56203053Q00DFB01B378E03083Q000CB2DAF514BADCA103043Q00D544DBAE030C3Q002AE931A702CC2B3F3BE131F303083Q001F6B8043874AA55F027Q0040030C3Q00412Q64546F2Q676C65526F77030D3Q00EBFCF54E4AA898DCFD5F46B4CC03063Q00D1B8889C2D2103093Q0041696D537469636B7903163Q0034C07A1FF826C1780AB7138853278E47EB7C1ABB0BCD03053Q00D867A81568030A3Q0053686F7741696D464F56030D3Q00412Q645374652Q706572526F77030A3Q0059A44EA677B90382579B03043Q00C418CD23026Q003440025Q00C0824003063Q0041696D464F5603103Q000F82EE04219FA32001BDA3252187EC1403043Q00664EEB83031E3Q00C9233B4B5331B931E93D740C1664843AFB3E78041469EA07F7213B504F7003083Q00549A4E54242759D7026Q003E4003093Q0041696D536D2Q6F7468030C3Q00D0E04E1821F4F242590BFEE403053Q00659D813638025Q0088A340030A3Q0041696D4D617844697374030A3Q002AA886A7635A15AC89A003063Q00197DC9EACB43030C3Q0041696D57612Q6C436865636B03143Q0050F3160C06225352FA17001F221739BC334D3B6E03073Q0073199478637447030B3Q0041696D49676E6F72654B4F03193Q00253AB72B53097D9A36441B7DF664710331B027444C09BC254C03053Q00216C5DD944030D3Q0041696D49676E6F72654372657703113Q00F24CAFA2C94EE18BD459A2A8DD42A4A1DF03043Q00CDBB2BC1030B3Q0041696D49676E6F72652Q4603133Q00CA7317D8FB6645ECEA6004D9FB322ACDFC7B1103043Q00BF9E1265030C3Q00546172676574537472616665030D3Q00F6D795B6A9C083B5B6ABCCD69403053Q00CFA5A3E7D7030A3Q0053747261666544697374030C3Q00F5EDEB57227586CAE953217403063Q0010A62Q993644030B3Q0053747261666553702Q656403043Q00FCB2CD4303073Q0099B2D3A0265441031F3Q00B2195F2F8B084E228D051A6DC22A543F8B46762481001A1987185527940E4803043Q004BE26B3A03043Q007CDB027903073Q00AD38BE711A71A203423Q00EACB390AB7DBD72302B7C8D12015F2C5CD2C11FEC4D06D4EB7DBD13E0CE3C2D12304FB8BDA2416E7C7DF2E00FACED03945E1CED22206FEDFC76D17F2D8D12113F2D903053Q0097ABBE4D6503093Q00ED2EEB9AEF741FC62703073Q006BA54F98C9981D03083Q007256F8CA5A7B524A03063Q001F372E88AB34031A3Q00F426DDF6DD2D9CD9DE3ED9F9D426C8B4E13AD9F0D82BC8FDDE2603043Q0094B148BC030A3Q0041696D5072656469637403143Q0087A343DCE6865EDDA1F667C1A3B25ED0B2BF58DD03043Q00B3C6D637030F3Q004175746F50696E675072656469637403163Q00C0057C7105E3E209767F46C7B03F717749D6B044373F03063Q00B3906C121625030D3Q004175746F50696E675363616C6503163Q00EBA2159CCECAE32B9BCAC2AA189DC6C9AD5BC1C2D5EA03053Q00AFA6C37BE9025Q00C07240030F3Q004D616E75616C507265646963744D73030D3Q00DDC74E46FCF9C74F09DDE0C65803053Q00908FA23D2903173Q00C1DA0F1058923EF0933256749436F493554822C963B19A03073Q005380B37D3012E7026Q0049C0026Q005440030D3Q004A756D704F2Q6673657450637403043Q0073B6FED803063Q007E3DD793BD2703173Q004BF6114076EB5D6471F25D0338CB0F4C7FF818577AF00903043Q0025189F7D03043Q00FEA3664103043Q0022BAC61503463Q00D007CA56D1B82FD053EAF906C151C7EA46C258D6D901C81D89B83DD559C3EC0DE852D7EB0DF5522QD15A851682D507D04EC7B620CC4982F90BD752D1EB48C451CEB80FD053D103053Q00A29868A53D03093Q00E52EA14E67ECD92CBA03063Q0085AD4FD21D1003093Q00A472E43F847DE1048303043Q004BED1C8D030D3Q0053696C656E74456E61626C656403093Q00F351EFB92E15E0E4D803083Q0081BC3FACD14F7B8703083Q0065FCF6CC4EE0E3C903043Q00AD20848603163Q007D1307F8EE02C4421E06FBEE17E2785B2BE6BC32C14B03073Q00AD2E7B688FCE51030D3Q0053686F7753696C656E74464F56030A3Q0087142E8F4B974192321403073Q0061D47D42EA25E303093Q0053696C656E74464F5603103Q00B9EABA30109EA3901A28CAC0B939119803053Q007EEA83D655030F3Q00B7DC455F41909561535BC4E52Q485B03053Q002FE4B5293A03153Q0095F5D53E0D245F8EF5CD7B20381EA8FFDC7B4B755603073Q007FC69CB95B6350030F3Q0053696C656E744869744368616E636503113Q00C613C0F5A91F79EEE71FC8F9A41F30D1FB03083Q00BE957AAC90C76B59030D3Q0053696C656E745072656469637403113Q00010CFDFBF02645C6FFF23E45D2F6FB310E03053Q009E5265919E030F3Q0053696C656E7457612Q6C436865636B03153Q0043F70E134A64BE2B114A7FEC07566F7EF1011D417403053Q0024109E6276030E3Q0053696C656E7449676E6F72654B4F03193Q00F31FCFFE56FC67CCC718CCE95DA804F7C50183B418DC22E4CD03083Q0085A076A39B38884703103Q0053696C656E7449676E6F726543726577030A3Q00C2B078F5B11AA7F4AD6503073Q00D596C21192D67F030E3Q005472692Q676572456E61626C6564030B3Q002FBBADD341A1B07630ACBD03083Q00567BC9C4B426C4C203123Q00C3FAD0A8F0EDCBEFD3EDD5AEEEA891A2E4A103043Q00CF9788B9030E3Q005472692Q67657244656C61794D7303113Q009C912185737D63E8AB2D8370385EA68F3103073Q0011C8E348E21418030F3Q005472692Q676572486561644F6E6C7903043Q009E4016D203083Q009FD0217BB7A9918F03183Q00C256392FF7487815FA5B3525B212103FF552343FF5522C7F03043Q0056923A5803043Q007CDAF9C303083Q009A38BF8AA0CE895603393Q00B251E788693D89819158F98B3C1288CB8E55FC80742EC1CF8E58F8943C2D88D88E19E1827D37CEE7A916E1866E3D84D8C65AFA8B732888C28103083Q00ACE63995E71C5AE103093Q002AAB95E13FD216A98E03063Q00BB62CAE6B24803093Q0008EFAD244320ED8B3E03053Q002A4181C450030C3Q004368616D73456E61626C656403093Q002D447ED2160905EB0603083Q008E622A3DBA77676203083Q001DA7120936BB070C03043Q006858DF62030A3Q00602QF2DA0AAD69F8E6CB03063Q008D249782AE62030B3Q00A775CE02963AF6058177C703043Q006DE41AA2030A3Q0078ECF174A0C551E9F26A03063Q00863E859D1880030D3Q0028B00ED526BFD3478615D520A303073Q00B667C57AB94FD103153Q00D58EED7B407CE186EF641049E182EF741908BBC2A803063Q002893E781176003113Q004368616D7346692Q6C5472616E7350637403183Q005AED9849B2A2D935CC9E44B5BFCC74EA894BB8B59C3DBDC503073Q00BC1598EC25DBCC03143Q004368616D734F75746C696E655472616E73506374031C3Q0067E63B0800C13E0B48E53E0B48FD772D43FD3E1A45A9030D52EE321803043Q006C20895703143Q004368616D73486967686C6967687454617267657403043Q0084E90DA303083Q0039CA8860C64F992B03173Q009B2FABBE88B5B88E109AE7CBE7D1A527A3A48CB3F7B93003073Q0098CB43CAC7EDC703043Q00DE46B30C03083Q00869A23C06F7F1519033F3Q00EA0246292FC0B6231B4A22DDA0231A4660FA88664F4A01C0B5291B4A22D3AA35454A27C7B666010F2CD6F46622440F92AB32081E259EF835070B30DEB1280C03063Q00B2D846696A4003093Q00172A69C5DEDCC0833703083Q00E05F4B1A96A9B5B403093Q0022D4D13C4DAD7A24D403073Q00166BBAB84824CC030A3Q00457370456E61626C656403093Q00C8B307460FE9BA214A03053Q006E87DD442E03083Q00C62E1CEAC0B73EE703073Q005B83566C8BAED303053Q00D924A0124E03053Q003D9B4BD87703063Q00457370426F7803103Q0027A4A0325D1B9D26A4AA7C6B1DC408AE03073Q00BD64CBD25C386903093Q00457370436F726E657203053Q000150F02D3C03043Q00484F319D03073Q004573704E616D65030A3Q00A0B530B09CB8719E89A203043Q00DCE8D051030C3Q004573704865616C746842617203093Q00D4ACE83F3E1A83F4AC03073Q00C195DE85504C3A030B3Q0045737041726D6F72426172030B3Q00EE5843D6866A4AD3D6524103043Q00B2A63D2F03093Q00457370576561706F6E03083Q00DF43FB6ECB30F84F03063Q005E9B2A881AAA030B3Q0045737044697374616E6365031B3Q00B72B27A1912C66FDBF14689AB9701D97A8141BFABF1C1490B3026F03043Q00D5E45F4603093Q0045737053746174757303073Q001EA9C3877238A803053Q00174ADBA2E4030A3Q004573705472616365727303103Q001CD576EF1638FE068B322AF247A1383C03053Q005B598626CF025Q00C06240030A3Q004573704D61784469737403143Q0077E6C72153FB294BEDC33317901748EFD13301C303073Q0047248EA85673B0030E3Q0045737053686F774B6E6F636B656403043Q00F1A07FBA03083Q0029BFC112DF63DE36031B3Q008D09F16A89A234C426AFB866816A9DA434CB2EEA9D2FD43FABA73503053Q00CACB46A74A03043Q000804CF3003053Q00114C61BC53033C3Q00A135D820398D4CE3A308EF77228A45A4966B992722864FAA8633DC33708242AEC523D6237CC34AAD912E94353C8A45A7C967DF223C8F49B18C20D12303083Q00C3E547B95750E32B03093Q00C8FD1363F8E9E8035803053Q008F809C603003083Q009DC9E01319BCD4F403053Q0077D8B19072031D3Q00E825EE43D03AB971C126EE02EC27F840C52CFD02EF06CF02FB20F745DA03043Q0022A94999030D3Q00416C7761797353686F77464F5603123Q008CC33DCB8CE50787AFE84BA8A3FE0887AFFF03043Q00EBCA8C6B03093Q00464F5646692Q6C6564030F3Q002A5B02E8C637F6C605602DE8A162BE03083Q00A56C1454C8894797030D3Q00464F564F70616369747950637403143Q0049BC249F3A802A9A7DB13FC849BA2A9876BD258D03043Q00E81AD44B030C3Q0053686F77536E61706C696E6503133Q0004417DFFB7075B77ECFE345D7BE7F9776D7DFC03053Q009757291288030B3Q0053686F7750726564446F74031C3Q007AA1DED9B36BAADAC0FB499CDAC2FF42EF8C90D857AED9D8FC5AA1CD03053Q009E3BCFAAB003093Q00416E7469426C696E64030A3Q00694B3F458E5D5734419803053Q00EC2F3E5329030A3Q0046752Q6C62726967687403063Q00D4A6601DA58503063Q00E29AC9405BCA03053Q004E6F466F6703113Q00E25C0E0C45B1816A1C154FAEC0093B377C03063Q00DCA1297D782A030C3Q00437573746F6D43616D464F5603103Q009F70AD0BAE70E0289347E038BD7DB50B03043Q006EDC11C0026Q005E4003093Q0043616D657261464F5603043Q005A78391F03083Q00C71419547A8B579103153Q00662A909D1AEC4249EEBE1EEF43499BEE36EB441BD203063Q008A2769BDCE7B03043Q003B029A2E03083Q009F7F67E94D9399AF03453Q0024D6F6AB4DCE47E3F0AF50DB0EFEE3EA42D217F1F7B945D847D2EBAE59FD02FCEBA949DF1EB0A2EA47D908E5EAAE45CF47E6E1A64FC80EE4FDEA1E8B53A0A4AC52CE02EAE103063Q00AB679084CA2003093Q00382EFA3F0726FD0F1803043Q006C704F8903083Q001ADA6429A305EC3103083Q00555FA21448CD6189030C3Q00D4DB38DD00FD8DC4ED2FD90903073Q00AD979D4ABC6D98030C3Q0053702Q6564456E61626C656403113Q00072E2ADCD15195C42504339DEF44D0F62003083Q0093446858BDBC34B5026Q003040025Q0080664003093Q0057616C6B53702Q656403183Q00378988C215C8B8C01F8D8F9052A985C95AA59EC319848E9903043Q00B07AE8EB030C3Q004D6163726F456E61626C656403103Q00AD74395DE1C0413548E98C707A64EB9903053Q008EE0155A2F030B3Q0059D52444ABCBB664D1225203073Q00E514B44736C4EB026Q003940025Q00806B40030A3Q004D6163726F53702Q6564031C3Q000870D5EAB8998C2669C5ECE2A4C0614CC4EFFAAB846652CEF4DD9AC903073Q00E0491EA18395CA030C3Q00416E7469536C6F77646F776E03173Q00D8EBF759FFECE555B1CFE45DE1A5B979FCF5E45CE2E0B803043Q003091859103073Q00496E664A756D70030E3Q007B59A1E1910E4F42BBF79104555C03063Q004C3A2CD58EB103043Q0042686F7003043Q00E5251F2803053Q0018AB44724D03143Q00CE3E1D6186D801EDC9114912C19E2AA2EC11594203083Q00CD8F7D3032E7BE6403043Q00E5A2070603083Q00C2A1C774658183BF03393Q00D621DAA7B780E320D19EF2AEE327C1BCEEEDCE2BCCB1D0BBFE2B88A1F9B1F825C6ABF2B1AC6CCAB1E7A3FF37CDBBB781C401EB83D290D3758103063Q00C28C44A8C89703093Q006AFAC616E24BEFD62D03053Q0095229BB54503083Q0026E5C5FB0DF9D0FE03043Q009A639DB5030B3Q00AB03F5E0C9830EEEACE98903053Q008CED6F8CC0030A3Q00466C79456E61626C6564030E3Q002015645832167A1F0A1C3D33030003043Q007866791D03093Q008AEFA07B9FF3BC3EA803043Q005BCC83D903083Q00466C7953702Q656403063Q00E0F056D8BACD03073Q009EAE9F35B4D3BD03063Q004E6F636C697003043Q007CFCE0D803063Q00D5329D8DBD1703133Q00DD2989A273B0BE60C48167B0F12B85B47BABF003063Q00C49E46E4C01203043Q006E5A024D03053Q00B92A3F712E03413Q00F5C835365BC6D82D361AD09161380EC0D2612A0FDBD031755BD5D3353056C7C92E340B989D223808DC9D313018DFC831755BF7F5041A30F1EF1E735BD6D12E3A1003053Q007BB4BD415903093Q00EA8DE3D79ECB98F3EC03053Q00E9A2EC908403083Q0097DCEE1BB7F25AB603073Q003FD2A49E7AD99603153Q0012DEE2E309CA36C7F9ED4DB83CC5B6BC09D93EC6F903063Q009853AB968C29030A3Q004175746F52656C6F616403173Q00A3F0973C94281C8DE89373FF150781EE863794350D83F703073Q0068E285E353B47B03093Q004175746F53746F6D7003183Q00220537594E38375F0E1B6318300A35554302251028450C1903043Q0030636B4303093Q00416E746953746F6D70030E3Q00FDA76ED86D5FCCA96D900C6ECCA703063Q001BBEC61DB04D03083Q004361736841757261030F3Q00CC4AEE3CE96FFA59FC749B4FE14CF803063Q002E8F2B9D54C9026Q003840030D3Q00436173684175726152616E6765031A3Q00646D46D24D16DB443875EA7A30E3724A69881F21CD5A7742C74C03073Q00A8371836A23F73030D3Q00426C6F636B436865636B65727303083Q0036F434899FEF31D103063Q00AE779A40E0B203073Q00416E746941666B03063Q0069706169727303043Q00047FC87E03083Q00844A1EA51B65C77A031A3Q001BE2F3A2B7BAA63BF4BFE1E784A126E4F4E794BDBB3FA7DDB2BE03073Q00D44F879F2QC7D503043Q005DA5A64403073Q007819C0D5273CB703373Q003E412C5C584D3E2Q58543A441D50305A0C537F0E586333411B4B1B4D0C453C5C17527F5B104F2F2Q08552D4B10412C4D58483A4408452D03043Q002878205F03093Q0012AA2A49B8162EA83103063Q007F5ACB591ACF03083Q00F82DBFCA07F9D83103063Q009DBD55CFAB6903083Q00EAAEDBB417CFAED603053Q0063A6C1B8D5030C3Q00412Q64416374696F6E526F7703143Q00E2B28CBE1C85C4A3C0AF03CAFAB883BA1883D9B903063Q00EAB6D7E0DB6C03083Q00F484B730D08EA92103043Q0055A0E1DB03093Q0043C0DEAF1AE5AD327D03083Q005710A8B1DF3AACD903163Q0016D8409D0831C15CDE2F31C919EE333BDD19F42F31C003053Q005B54AD39BD03093Q0021AC05FFAB9632AC1503063Q00B670D96C9CC003043Q00C6221E2903053Q003A8843734C030D3Q00D2A5D65F8C27BE4FF0BED1568B03083Q003D91CAB839E540CB03043Q0078579A4403043Q00273C32E9032B3Q002932B529C227A0E30836B0388D3AB7E30936B7388B26B5B05A27AC6C8E27B1A21673891FAD06F2A5133FA603083Q00C37A53C34CE248D203093Q00CCD528CD36EDC038F603053Q004184B45B9E03083Q002064C12F0B78D42A03043Q004E651CB103153Q0021F8F9C9F7F33600EBEAC2A3901017EDFBC5B9D73003073Q004372998FACD7B003043Q008DA3F80B03043Q006EDEC28E03133Q003BD61AAD129216CF1EAD129212CD0FA05CA60403063Q00C177B97BC93203043Q005B07F82203073Q007F176899466F19030A3Q00496E707574426567616E03073Q00436F2Q6E65637403053Q0049646C6564030E3Q00506C6179657252656D6F76696E6703073Q005374652Q70656403123Q001BEDEBBCFD531CCD10EBE1B5C14F36C83DF603083Q00AC58848ED1932A5803103Q0042696E64546F52656E64657253746570030E3Q0052656E6465725072696F7269747903063Q0043616D65726103053Q0056616C756503093Q0048656172746265617403083Q004F6E556E6C6F616403053Q007072696E7403063Q00666F726D617403203Q0085F312045A7E26F0E70F076A3013B1F11F0453301BBFB0330E58747FF6B51F4803073Q005FDE907B61371003083Q00504C4143455F494400550D2Q00123F3Q00013Q0020295Q000200123F000100013Q00202900010001000300123F000200013Q00202900020002000400123F000300053Q0006240003000A00010001000476012Q000A000100123F000300063Q0006A90003000F00013Q000476012Q000F00010020290004000300070006240004001000010001000476012Q0010000100025E01045Q00123F000500083Q00202900050005000900123F000600083Q00202900060006000A00068401070001000100062Q008A012Q00064Q008A017Q008A012Q00044Q008A012Q00014Q008A012Q00024Q008A012Q00053Q00123F0008000B3Q00123F0009000C4Q004C0008000200022Q008A010900073Q0012B3000A000D3Q0012B3000B000E4Q00BB0009000B00020006150008002900010009000476012Q0029000100123F0008000C4Q009500080001000200202900080008000F0006240008003200010001000476012Q0032000100123F000800103Q00202900080008000F0006240008003200010001000476012Q0032000100123F000800103Q0020290008000800110006240008003200010001000476012Q003200012Q0027010800083Q0006240008005A00010001000476012Q005A000100123F000900123Q000684010A0002000100012Q008A012Q00074Q002A00090002000A0006A90009005A00013Q000476012Q005A000100123F000B000B4Q00A5010C000A6Q000B000200024Q000C00073Q00122Q000D00133Q00122Q000E00146Q000C000E000200062Q000B005A0001000C000476012Q005A00012Q00FC000B000A3Q000E430015005A0001000B000476012Q005A000100123F000B00164Q008A010C000A4Q004C000B000200020006A9000B005A00013Q000476012Q005A000100123F000C00124Q008A010D000B4Q002A000C0002000D0006A9000C005A00013Q000476012Q005A000100123F000E000B4Q00A5010F000D6Q000E000200024Q000F00073Q00122Q001000173Q00122Q001100186Q000F0011000200062Q000E005A0001000F000476012Q005A00012Q008A0108000D3Q0006240008005D00010001000476012Q005D00012Q0043012Q00014Q009D00093Q00042Q0012010A00073Q00122Q000B00193Q00122Q000C001A6Q000A000C000200202Q0009000A001B4Q000A00073Q00122Q000B001C3Q00122Q000C001D6Q000A000C000200202Q0009000A001E4Q000A00073Q00122Q000B001F3Q00122Q000C00206Q000A000C00024Q000B00073Q00122Q000C00213Q00122Q000D00226Q000B000D00024Q0009000A000B4Q000A00073Q00122Q000B00233Q00122Q000C00246Q000A000C00024Q000B00073Q00122Q000C00253Q00122Q000D00266Q000B000D00024Q0009000A000B00122Q000A00273Q00202Q000A000A00284Q000C00073Q00122Q000D00293Q00122Q000E002A6Q000C000E6Q000A3Q000200122Q000B00273Q00202Q000B000B00284Q000D00073Q00122Q000E002B3Q00122Q000F002C6Q000D000F6Q000B3Q000200122Q000C00273Q00202Q000C000C00284Q000E00073Q00122Q000F002D3Q00122Q0010002E6Q000E00106Q000C3Q000200122Q000D00273Q00202Q000D000D00284Q000F00073Q00122Q0010002F3Q00122Q001100306Q000F00116Q000D3Q000200122Q000E00273Q00202Q000E000E00284Q001000073Q00122Q001100313Q00122Q001200326Q001000126Q000E3Q000200122Q000F00273Q00202Q000F000F00284Q001100073Q00122Q001200333Q00122Q001300346Q001100136Q000F3Q000200122Q001000273Q00202Q0010001000284Q001200073Q00122Q001300353Q00122Q001400366Q001200146Q00103Q000200122Q001100273Q00202Q0011001100284Q001300073Q001275001400373Q00122Q001500386Q001300156Q00113Q00024Q001200123Q00122Q001300123Q00068401140003000100022Q008A012Q00124Q008A012Q00074Q00770113000200010020290013000A00390006A9001300BF00013Q000476012Q00BF000100206400140013003A2Q004C001400020002000624001400C000010001000476012Q00C000012Q0027011400143Q00202900150008003B2Q00A600163Q00064Q001700073Q00122Q0018003C3Q00122Q0019003D6Q0017001900024Q001800073Q00122Q0019003E3Q00122Q001A003F6Q0018001A00024Q0016001700182Q008A011700073Q001203011800403Q00122Q001900416Q00170019000200202Q0018000900424Q0016001700184Q001700073Q00122Q001800433Q00122Q001900446Q0017001900024Q001800073Q0012B3001900453Q001281001A00466Q0018001A00024Q0016001700184Q001700073Q00122Q001800473Q00122Q001900486Q00170019000200122Q001800493Q00202Q00180018004A00202Q00180018004B2Q00900116001700184Q001700073Q00122Q0018004C3Q00122Q0019004D6Q0017001900022Q008A011800073Q0012B30019004E3Q00120C001A004F6Q0018001A00024Q0016001700184Q001700073Q00122Q001800503Q00122Q001900516Q0017001900024Q001800073Q00122Q001900523Q00122Q001A00534Q00BB0018001A00022Q00580016001700182Q004C001500020002000624001500F800010001000476012Q00F800012Q0043012Q00013Q0020640016000B00542Q008A011800073Q0012B3001900553Q0012B3001A00564Q00FB0018001A4Q008601163Q00020020640017000B00542Q008A011900073Q0012B3001A00573Q0012B3001B00584Q00FB0019001B4Q008601173Q00020006A90017000E2Q013Q000476012Q000E2Q010020640018001700542Q00A8001A00073Q00122Q001B00593Q00122Q001C005A6Q001A001C6Q00183Q000200062Q0018000F2Q010001000476012Q000F2Q012Q0027011800184Q0027011900193Q00123F001A00123Q000684011B0004000100032Q008A012Q000B4Q008A012Q00074Q008A012Q00194Q0077011A000200012Q0027011A001A3Q00123F001B00123Q000684011C0005000100032Q008A012Q000B4Q008A012Q00074Q008A012Q001A4Q0077011B00020001000684011B0006000100022Q008A012Q00074Q008A012Q00134Q0023001C3Q00244Q001D00073Q00122Q001E005B3Q00122Q001F005C6Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E005E3Q00122Q001F005F6Q001D001F00024Q001E00073Q00122Q001F00603Q00122Q002000616Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00623Q00122Q001F00636Q001D001F00024Q001E00073Q00122Q001F00643Q00122Q002000656Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00663Q00122Q001F00676Q001D001F00024Q001E00073Q00122Q001F00683Q00122Q002000696Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E006A3Q00122Q001F006B6Q001D001F00024Q001E00073Q00122Q001F006C3Q00122Q0020006D6Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E006E3Q00122Q001F006F6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00713Q00122Q001F00726Q001D001F000200202Q001C001D00734Q001D00073Q00122Q001E00743Q00122Q001F00756Q001D001F000200202Q001C001D00764Q001D00073Q00122Q001E00773Q00122Q001F00786Q001D001F000200202Q001C001D00794Q001D00073Q00122Q001E007A3Q00122Q001F007B6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E007C3Q00122Q001F007D6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E007E3Q00122Q001F007F6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00803Q00122Q001F00814Q0075011D001F000200202Q001C001D00704Q001D00073Q00122Q001E00823Q00122Q001F00836Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00843Q00122Q001F00854Q0075011D001F000200202Q001C001D00704Q001D00073Q00122Q001E00863Q00122Q001F00876Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00883Q00122Q001F00894Q0075011D001F000200202Q001C001D008A4Q001D00073Q00122Q001E008B3Q00122Q001F008C6Q001D001F000200202Q001C001D008D4Q001D00073Q00122Q001E008E3Q00122Q001F008F4Q00BB001D001F00022Q0068011E00073Q00122Q001F00903Q00122Q002000916Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00923Q00122Q001F00936Q001D001F000200202Q001C001D00942Q00CF001D00073Q00122Q001E00953Q00122Q001F00966Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00973Q00122Q001F00986Q001D001F000200202Q001C001D00992Q00CF001D00073Q00122Q001E009A3Q00122Q001F009B6Q001D001F000200202Q001C001D009C4Q001D00073Q00122Q001E009D3Q00122Q001F009E6Q001D001F000200202Q001C001D005D2Q008A011D00073Q0012B3001E009F3Q0012B3001F00A04Q0070001D001F000200202Q001C001D00A14Q001D00073Q00122Q001E00A23Q00122Q001F00A36Q001D001F00024Q001E00073Q00122Q001F00A43Q00122Q002000A56Q001E002000022Q0090011C001D001E4Q001D00073Q00122Q001E00A63Q00122Q001F00A76Q001D001F000200203F011C001D008A4Q001D00073Q00122Q001E00A83Q00122Q001F00A96Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00AA3Q00122Q001F00AB6Q001D001F000200203F011C001D00704Q001D00073Q00122Q001E00AC3Q00122Q001F00AD6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00AE3Q00122Q001F00AF6Q001D001F000200203F011C001D00704Q001D00073Q00122Q001E00B03Q00122Q001F00B16Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00B23Q00122Q001F00B36Q001D001F0002002054011C001D005D2Q0022011D00073Q00122Q001E00B43Q00122Q001F00B56Q001D001F00024Q001E00073Q00122Q001F00B63Q00122Q002000B76Q001E002000024Q001C001D001E4Q001D00073Q001235011E00B83Q00122Q001F00B96Q001D001F000200202Q001C001D00BA4Q001D00073Q00122Q001E00BB3Q00122Q001F00BC6Q001D001F000200202Q001C001D005D4Q001D00073Q0012B3001E00BD3Q0012B3001F00BE4Q0070001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00BF3Q00122Q001F00C06Q001D001F00024Q001E00073Q00122Q001F00C13Q00122Q002000C26Q001E002000022Q0090011C001D001E4Q001D00073Q00122Q001E00C33Q00122Q001F00C46Q001D001F00022Q008A011E00073Q0012B3001F00C53Q00120C002000C66Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00C73Q00122Q001F00C86Q001D001F00024Q001E00073Q00122Q001F00C93Q00122Q002000CA4Q00BB001E002000022Q0090011C001D001E4Q001D00073Q00122Q001E00CB3Q00122Q001F00CC6Q001D001F00022Q0068011E00073Q00122Q001F00CD3Q00122Q002000CE6Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00CF3Q00122Q001F00D06Q001D001F000200202Q001C001D00BA2Q00CF001D00073Q00122Q001E00D13Q00122Q001F00D26Q001D001F000200202Q001C001D00154Q001D00073Q00122Q001E00D33Q00122Q001F00D46Q001D001F000200202Q001C001D00702Q00CF001D00073Q00122Q001E00D53Q00122Q001F00D66Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00D73Q00122Q001F00D86Q001D001F000200202Q001C001D00702Q00CF001D00073Q00122Q001E00D93Q00122Q001F00DA6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00DB3Q00122Q001F00DC6Q001D001F000200202Q001C001D00702Q00CF001D00073Q00122Q001E00DD3Q00122Q001F00DE6Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00DF3Q00122Q001F00E06Q001D001F000200202Q001C001D00702Q00CF001D00073Q00122Q001E00E13Q00122Q001F00E26Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00E33Q00122Q001F00E46Q001D001F000200202Q001C001D00702Q00CF001D00073Q00122Q001E00E53Q00122Q001F00E66Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00E73Q00122Q001F00E86Q001D001F000200202Q001C001D005D2Q008A011D00073Q0012B3001E00E93Q0012B3001F00EA4Q00BB001D001F0002002054011C001D00EB2Q008A011D00073Q0012B3001E00EC3Q0012B3001F00ED4Q00BB001D001F0002002048011C001D00704Q001D00073Q00122Q001E00EE3Q00122Q001F00EF6Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00F03Q00122Q001F00F16Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00F23Q00122Q001F00F36Q001D001F000200202Q001C001D00704Q001D00073Q00122Q001E00F43Q00122Q001F00F56Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00F63Q00122Q001F00F76Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00F83Q00122Q001F00F96Q001D001F000200202Q001C001D005D4Q001D00073Q00122Q001E00FA3Q00122Q001F00FB6Q001D001F00024Q001E00073Q00122Q001F00FC3Q00122Q002000FD6Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E00FE3Q00122Q001F00FF6Q001D001F00024Q001E00073Q00122Q001F2Q00012Q00122Q0020002Q015Q001E002000024Q001C001D001E4Q001D00073Q00122Q001E0002012Q00122Q001F0003015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0004012Q00122Q001F0005015Q001D001F000200122Q001E0006015Q001C001D001E4Q001D00073Q00122Q001E0007012Q00122Q001F0008015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0009012Q00122Q001F000A015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E000B012Q00122Q001F000C015Q001D001F00024Q001E00016Q001C001D001E4Q001D00073Q0012B3001E000D012Q00123E011F000E015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E000F012Q00122Q001F0010015Q001D001F000200122Q001E0011015Q001C001D001E4Q001D00073Q00122Q001E0012012Q00122Q001F0013015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0014012Q00122Q001F0015015Q001D001F000200122Q001E0016015Q001C001D001E4Q001D00073Q00122Q001E0017012Q00122Q001F0018015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0019012Q00122Q001F001A015Q001D001F000200122Q001E001B015Q001C001D001E4Q001D00073Q00122Q001E001C012Q00122Q001F001D015Q001D001F000200122Q001E0006015Q001C001D001E4Q001D00073Q00122Q001E001E012Q00122Q001F001F015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0020012Q00122Q001F0021015Q001D001F000200122Q001E0022015Q001C001D001E4Q001D00073Q00122Q001E0023012Q00122Q001F0024015Q001D001F000200122Q001E0025015Q001C001D001E4Q001D00073Q00122Q001E0026012Q00122Q001F0027015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0028012Q00122Q001F0029015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E002A012Q00122Q001F002B015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E002C012Q00122Q001F002D015Q001D001F00022Q000A001E00014Q0048001C001D001E4Q001D00073Q00122Q001E002E012Q00122Q001F002F015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0030012Q00122Q001F0031013Q0080011D001F00024Q001E8Q001C001D001E4Q001D00073Q00122Q001E0032012Q00122Q001F0033015Q001D001F00024Q001E8Q001C001D001E4Q001D00073Q0012B3001E0034012Q0012B3001F0035013Q00BB001D001F00022Q000A001E6Q0090011C001D001E4Q001D00073Q00122Q001E0036012Q00122Q001F0037015Q001D001F00020012B3001E00944Q0048001C001D001E4Q001D00073Q00122Q001E0038012Q00122Q001F0039015Q001D001F00024Q001E00016Q001C001D001E4Q001D00073Q00122Q001E003A012Q00122Q001F003B013Q00BB001D001F00022Q000A001E00014Q0058001C001D001E2Q009D001D3Q00082Q008A011E00073Q0012B3001F003C012Q0012B30020003D013Q00BB001E0020000200123F001F003E012Q0012B30020003F013Q0057001F001F00200012B300200040012Q0012B300210041012Q00121501220011015Q001F002200024Q001D001E001F4Q001E00073Q00122Q001F0042012Q00122Q00200043015Q001E0020000200122Q001F003E012Q00122Q0020003F015Q001F001F00200012B300200041012Q0012B300210044012Q00121501220045015Q001F002200024Q001D001E001F4Q001E00073Q00122Q001F0046012Q00122Q00200047015Q001E0020000200122Q001F003E012Q00122Q0020003F015Q001F001F00200012B300200006012Q0012B300210048012Q0012B30022008D4Q00BB001F002200022Q0058001D001E001F2Q008A011E00073Q001204001F0049012Q00122Q0020004A015Q001E0020000200122Q001F003E012Q00122Q0020003F015Q001F001F002000122Q00200045012Q00122Q0021004B012Q00122Q00220041015Q001F002200024Q001D001E001F4Q001E00073Q00122Q001F004C012Q00122Q0020004D015Q001E0020000200122Q001F003E012Q00122Q0020003F015Q001F001F002000122Q0020004E012Q00122Q0021008A3Q00122Q00220045015Q001F002200024Q001D001E001F4Q001E00073Q00122Q001F004F012Q00122Q00200050015Q001E0020000200122Q001F003E012Q00122Q0020003F015Q001F001F002000122Q00200051012Q00122Q00210051012Q00122Q00220052015Q001F002200024Q001D001E001F4Q001E00073Q00122Q001F0053012Q00122Q00200054015Q001E0020000200122Q001F003E012Q00122Q0020003F015Q001F001F002000122Q00200055012Q00122Q00210056012Q00122Q00220045015Q001F002200024Q001D001E001F4Q001E00073Q00122Q001F0057012Q00122Q00200058015Q001E0020000200122Q001F003E012Q00122Q0020003F015Q001F001F002000122Q00200045012Q00122Q00210059012Q00122Q0022005A015Q001F002200024Q001D001E001F4Q001E00056Q001F00073Q00122Q0020005B012Q00122Q0021005C015Q001F002100024Q002000073Q00122Q0021005D012Q00122Q0022005E015Q0020002200024Q002100073Q00122Q0022005F012Q00122Q00230060015Q0021002300024Q002200073Q00122Q00230061012Q00122Q00240062015Q0022002400024Q002300073Q00122Q00240063012Q00122Q00250064015Q0023002500022Q00ED002400073Q00122Q00250065012Q00122Q00260066015Q002400266Q001E3Q00012Q009D001F00014Q0037012000073Q00122Q00210067012Q00122Q00220068015Q0020002200024Q002100073Q00122Q00220069012Q00122Q0023006A015Q002100236Q001F3Q00012Q009D002000064Q0070012100073Q00122Q0022006B012Q00122Q0023006C015Q0021002300024Q002200073Q00122Q0023006D012Q00122Q0024006E015Q00220024000200122Q0023006F012Q00122Q00240070012Q0012B300250071012Q0012A20026001B015Q002700073Q00122Q00280072012Q00122Q00290073015Q002700296Q00203Q00012Q009D002100063Q0012B30022001B012Q0012B300230022012Q0012B300240074012Q0012B300250071012Q0012B300260075012Q0012A200270070015Q002800073Q00122Q00290076012Q00122Q002A0077015Q0028002A6Q00213Q00012Q009D002200034Q0096012300073Q00122Q00240078012Q00122Q00250079015Q0023002500024Q002400073Q00122Q0025007A012Q00122Q0026007B015Q0024002600024Q002500073Q00122Q0026007C012Q0012B30027007D013Q00780025002700024Q002600073Q00122Q0027007E012Q00122Q0028007F015Q002600286Q00223Q00012Q009D002300034Q0096012400073Q00122Q00250080012Q00122Q00260081015Q0024002600024Q002500073Q00122Q00260082012Q00122Q00270083015Q0025002700024Q002600073Q00122Q00270084012Q0012B300280085013Q00780026002800024Q002700073Q00122Q00280086012Q00122Q00290087015Q002700296Q00233Q00012Q009D002400024Q0096012500073Q00122Q00260088012Q00122Q00270089015Q0025002700024Q002600073Q00122Q0027008A012Q00122Q0028008B015Q0026002800024Q002700073Q00122Q0028008C012Q0012B30029008D013Q00FB002700294Q008600243Q00012Q009D002500014Q0037012600073Q00122Q0027008E012Q00122Q0028008F015Q0026002800024Q002700073Q00122Q00280090012Q00122Q00290091015Q002700296Q00253Q00012Q009D002600034Q0096012700073Q00122Q00280092012Q00122Q00290093015Q0027002900024Q002800073Q00122Q00290094012Q00122Q002A0095015Q0028002A00024Q002900073Q00122Q002A0096012Q0012B3002B0097013Q00780029002B00024Q002A00073Q00122Q002B0098012Q00122Q002C0099015Q002A002C6Q00263Q00012Q009D0027000A4Q00E600283Q00024Q002900073Q00122Q002A009A012Q00122Q002B009B015Q0029002B00024Q002A00073Q00122Q002B009C012Q00122Q002C009D015Q002A002C00024Q00280029002A4Q002900073Q00122Q002A009E012Q00122Q002B009F015Q0029002B000200122Q002A00A0012Q00122Q002B00A1015Q002A002A002B00122Q002B00A2012Q00122Q002C00A3012Q00122Q002D00A4015Q002A002D00024Q00280029002A4Q00293Q00024Q002A00073Q00122Q002B00A5012Q00122Q002C00A6015Q002A002C00024Q002B00073Q00122Q002C00A7012Q00122Q002D00A8015Q002B002D00024Q0029002A002B4Q002A00073Q00122Q002B00A9012Q00122Q002C00AA015Q002A002C000200122Q002B00A0012Q00122Q002C00A1015Q002B002B002C00122Q002C00AB012Q00122Q002D00AC012Q00122Q002E00AD015Q002B002E00024Q0029002A002B4Q002A3Q00024Q002B00073Q00122Q002C00AE012Q00122Q002D00AF015Q002B002D00024Q002C00073Q00122Q002D00B0012Q00122Q002E00B1015Q002C002E00024Q002A002B002C4Q002B00073Q00122Q002C00B2012Q00122Q002D00B3015Q002B002D000200122Q002C00A0012Q00122Q002D00A1015Q002C002C002D00122Q002D00B4012Q00122Q002E00B5012Q00122Q002F00B6015Q002C002F00024Q002A002B002C4Q002B3Q00024Q002C00073Q00122Q002D00B7012Q00122Q002E00B8015Q002C002E00024Q002D00073Q00122Q002E00B9012Q00122Q002F00BA015Q002D002F00024Q002B002C002D4Q002C00073Q00122Q002D00BB012Q00122Q002E00BC015Q002C002E000200123F002D00A0012Q0012A2012E00A1015Q002D002D002E00122Q002E00BD012Q00122Q002F00BE012Q00122Q003000BF015Q002D003000024Q002B002C002D4Q002C3Q00024Q002D00073Q00122Q002E00C0012Q00122Q002F00C1015Q002D002F00024Q002E00073Q00122Q002F00C2012Q00122Q003000C3015Q002E003000024Q002C002D002E4Q002D00073Q00122Q002E00C4012Q00122Q002F00C5015Q002D002F000200122Q002E00A0012Q00122Q002F00A1015Q002E002E002F00122Q002F00C6012Q00122Q003000C7012Q00122Q003100C8015Q002E003100024Q002C002D002E4Q002D3Q00024Q002E00073Q00122Q002F00C9012Q00122Q003000CA015Q002E003000024Q002F00073Q00122Q003000CB012Q00122Q003100CC015Q002F003100024Q002D002E002F4Q002E00073Q00122Q002F00CD012Q00122Q003000CE015Q002E0030000200122Q002F00A0012Q00122Q003000A1015Q002F002F003000122Q003000CF012Q00122Q003100C7012Q00122Q003200D0015Q002F003200024Q002D002E002F4Q002E3Q00024Q002F00073Q00122Q003000D1012Q00122Q003100D2015Q002F003100024Q003000073Q00122Q003100D3012Q00122Q003200D4015Q0030003200024Q002E002F00304Q002F00073Q00122Q003000D5012Q00122Q003100D6015Q002F0031000200122Q003000A0012Q00122Q003100A1015Q00300030003100122Q003100D7012Q00122Q003200C7012Q00122Q003300D8015Q0030003300024Q002E002F00304Q002F3Q00024Q003000073Q00122Q003100D9012Q00122Q003200DA015Q0030003200024Q003100073Q00122Q003200DB012Q001215013300DC015Q0031003300024Q002F003000314Q003000073Q00122Q003100DD012Q00122Q003200DE015Q00300032000200122Q003100A0012Q00122Q003200A1015Q0031003100320012B3003200DF012Q00123A003300C7012Q00122Q003400E0015Q0031003400024Q002F003000314Q00303Q00024Q003100073Q00122Q003200E1012Q00122Q003300E2015Q0031003300024Q003200073Q0012B3003300E3012Q001215013400E4015Q0032003400024Q0030003100324Q003100073Q00122Q003200E5012Q00122Q003300E6015Q00310033000200122Q003200A0012Q00122Q003300A1015Q0032003200330012B3003300E7012Q00123A003400C7012Q00122Q003500E8015Q0032003500024Q0030003100324Q00313Q00024Q003200073Q00122Q003300E9012Q00122Q003400EA015Q0032003400024Q003300073Q0012B3003400EB012Q001215013500EC015Q0033003500024Q0031003200334Q003200073Q00122Q003300ED012Q00122Q003400EE015Q00320034000200122Q003300A0012Q00122Q003400A1015Q0033003300340012B3003400EF012Q0012B3003500C7012Q0012B3003600F0013Q00BB0033003600022Q00580031003200332Q00210127000A00012Q009D002800134Q003C002900073Q00122Q002A00F1012Q00122Q002B00F2015Q0029002B00024Q002A00073Q00122Q002B00F3012Q00122Q002C00F4015Q002A002C00024Q002B00073Q00122Q002C00F5012Q00122Q002D00F6015Q002B002D00024Q002C00073Q00122Q002D00F7012Q00122Q002E00F8015Q002C002E00024Q002D00073Q00122Q002E00F9012Q00122Q002F00FA015Q002D002F00024Q002E00073Q00122Q002F00FB012Q00122Q003000FC015Q002E003000024Q002F00073Q00122Q003000FD012Q00122Q003100FE015Q002F003100024Q003000073Q00122Q003100FF012Q00122Q00322Q00025Q0030003200024Q003100073Q00122Q00320001022Q00122Q0033002Q025Q0031003300024Q003200073Q00122Q00330003022Q00122Q00340004025Q0032003400024Q003300073Q00122Q00340005022Q00122Q00350006025Q0033003500024Q003400073Q00122Q00350007022Q00122Q00360008025Q0034003600024Q003500073Q00122Q00360009022Q00122Q0037000A025Q0035003700024Q003600073Q00122Q0037000B022Q00122Q0038000C025Q0036003800024Q003700073Q00122Q0038000D022Q00122Q0039000E025Q0037003900024Q003800073Q00122Q0039000F022Q00122Q003A0010025Q0038003A00024Q003900073Q00122Q003A0011022Q00122Q003B0012025Q0039003B00024Q003A00073Q00122Q003B0013022Q00122Q003C0014025Q003A003C00024Q003B00073Q00122Q003C0015022Q00122Q003D0016025Q003B003D00024Q003C00073Q00122Q003D0017022Q00122Q003E0018025Q003C003E00022Q0096013D00073Q00122Q003E0019022Q00122Q003F001A025Q003D003F00024Q003E00073Q00122Q003F001B022Q00122Q0040001C025Q003E004000024Q003F00073Q00122Q0040001D022Q0012B30041001E023Q00FB003F00414Q008600283Q00012Q000A002900014Q009D002A5Q000684012B0007000100012Q008A012Q002A3Q00124E012C000B3Q00122Q002D001F025Q002C000200024Q002D00073Q00122Q002E0020022Q00122Q002F0021025Q002D002F000200062Q002C00740501002D000476012Q0074050100123F002C000B3Q00123F002D001F023Q004C002C000200022Q008A012D00073Q0012B3002E0022022Q0012B3002F0023023Q00BB002D002F0002000615002C007F0501002D000476012Q007F050100123F002C000B3Q001269012D001F022Q00122Q002E00A1015Q002D002D002E4Q002C000200024Q002D00073Q00122Q002E0024022Q00122Q002F0025025Q002D002F000200062Q002C00800501002D000476012Q008005012Q0026012C6Q000A002C00014Q009D002D5Q000684012E0008000100022Q008A012Q002C4Q008A012Q002D4Q009D002F3Q00072Q007C013000073Q00122Q00310026022Q00122Q00320027025Q00300032000200122Q00310028025Q0031000F00314Q002F003000314Q003000073Q00122Q00310029022Q00122Q0032002A023Q00BB0030003200020012990131002B025Q0031000F00314Q002F003000314Q003000073Q00122Q0031002C022Q00122Q0032002D025Q0030003200020012990131002E025Q0031000F00314Q002F003000314Q003000073Q00122Q0031002F022Q00122Q00320030025Q00300032000200129901310031025Q0031000F00314Q002F003000314Q003000073Q00122Q00310032022Q00122Q00320033025Q00300032000200129901310034025Q0031000F00314Q002F003000314Q003000073Q00122Q00310035022Q00122Q00320036025Q00300032000200129901310037025Q0031000F00314Q002F003000314Q003000073Q00122Q00310038022Q00122Q00320039025Q0030003200020012B30031003A023Q00570031000F00312Q0058002F003000310012B30030003B023Q00570030000E00300006A9003000C105013Q000476012Q00C105010012B30030003B023Q00570030000E00300012B30031003C023Q0057003000300031000624003000C205010001000476012Q00C205010012B300300055012Q00123F0031003D022Q0012B3003200A1013Q00570031003100322Q008A013200073Q0012B30033003E022Q0012B30034003F023Q00FB003200344Q008601313Q00020012B300320040023Q008A013300073Q0012B300340041022Q0012B300350042023Q00BB0033003500022Q00580031003200330012B300320043023Q008A0133001B4Q00950033000100022Q00580031003200332Q009D00326Q009D00336Q009D00346Q0027013500373Q0012B3003800154Q000201398Q003A8Q003B8Q003C5Q00122Q003D00153Q00122Q003E00153Q00122Q003F00153Q00122Q004000153Q00122Q004100153Q00068401420009000100022Q008A012Q00074Q008A012Q000D3Q0006840143000A000100032Q008A012Q00134Q008A012Q00194Q008A012Q00073Q0006840144000B000100012Q008A012Q00073Q0006840145000C000100012Q008A012Q00073Q0006840146000D000100012Q008A012Q00073Q0006840147000E000100012Q008A012Q00073Q0006840148000F000100012Q008A012Q00073Q00068401490010000100012Q008A012Q00073Q000684014A0011000100022Q008A012Q00114Q008A012Q00073Q000684014B0012000100012Q008A012Q004A3Q000684014C0013000100042Q008A012Q000A4Q008A012Q00134Q008A012Q00074Q008A012Q00333Q000684014D0014000100022Q008A012Q00334Q008A012Q00073Q0012AE014E0044022Q00122Q004F00A1015Q004E004E004F4Q004E0001000200122Q004F0045022Q00122Q005000493Q00122Q00510046025Q00500050005100122Q00510047025Q0050005000512Q0058004E004F00500012B3004F0048023Q000A005000014Q0058004E004F0050000684014F0015000100042Q008A012Q00134Q008A012Q000E4Q008A012Q00074Q008A012Q004E3Q00068401500016000100022Q008A012Q00074Q008A012Q000E3Q00068401510017000100032Q008A012Q00074Q008A012Q004D4Q008A012Q004B3Q000684015200180001000A2Q008A012Q00134Q008A012Q000E4Q008A012Q00074Q008A012Q00444Q008A012Q00454Q008A012Q00474Q008A012Q00434Q008A012Q000D4Q008A012Q00504Q008A012Q004F3Q00068401530019000100022Q008A012Q00524Q008A012Q000A3Q0006840154001A000100042Q008A012Q00294Q008A012Q001C4Q008A012Q00534Q008A012Q00514Q000A00556Q0027015600593Q0012B3005A00154Q000A005B00013Q000684015C001B000100042Q008A012Q005A4Q008A012Q005B4Q008A012Q001C4Q008A012Q00543Q000684015D001C0001000E2Q008A012Q00554Q008A012Q00074Q008A012Q001A4Q008A012Q00564Q008A012Q00294Q008A012Q001C4Q008A012Q00544Q008A012Q00184Q008A012Q00574Q008A012Q00164Q008A012Q005C4Q008A012Q00584Q008A012Q00144Q008A012Q00593Q000684015E001D000100082Q008A012Q00554Q008A012Q00074Q008A012Q00564Q008A012Q001A4Q008A012Q00574Q008A012Q00184Q008A012Q00584Q008A012Q00594Q0073005F005D6Q005F000100014Q005F002E6Q006000073Q00122Q00610049022Q00122Q0062004A025Q006000626Q005F3Q00024Q0060002E6Q006100073Q0012B30062004B022Q0012410163004C025Q006100636Q00603Q00024Q0061002E6Q006200073Q00122Q0063004D022Q00122Q0064004E025Q006200646Q00613Q00024Q0062002E4Q008A016300073Q0012B30064004F022Q0012B300650050023Q00FB006300654Q008601623Q00020006A9005F007506013Q000476012Q007506010012B300630051022Q00123500640052025Q005F0063006400122Q00630053022Q00122Q00640054025Q005F0063006400122Q00630055025Q00648Q005F006300640006A90060008006013Q000476012Q008006010012B300630051022Q00123500640052025Q00600063006400122Q00630053022Q00122Q00640054025Q00600063006400122Q00630055025Q00648Q0060006300640006A90061008506013Q000476012Q008506010012B300630051022Q0012B300640052023Q00580061006300640006A90062009306013Q000476012Q009306010012B300630051022Q0012B300640056023Q00580062006300640012B300630053022Q00123500640057025Q00620063006400122Q00630058022Q00122Q00640059025Q00620063006400122Q00630055025Q006400016Q0062006300640006840163001E000100012Q008A012Q00343Q00025E0164001F3Q00068401650020000100032Q008A012Q00344Q008A012Q00074Q008A012Q002E3Q00068401660021000100012Q008A012Q00323Q00068401670022000100092Q008A012Q001C4Q008A012Q000E4Q008A012Q00664Q008A012Q00074Q008A012Q00324Q008A012Q00314Q008A012Q001D4Q008A012Q00444Q008A012Q00434Q009D00685Q00068401690023000100012Q008A012Q00683Q000684016A0024000100022Q008A012Q000E4Q008A012Q00073Q000684016B00250001000A2Q008A012Q00134Q008A012Q00074Q008A012Q001C4Q008A012Q003A4Q008A012Q000E4Q008A012Q000D4Q008A012Q006A4Q008A012Q00364Q008A012Q00384Q008A012Q00393Q0012B3006E005A023Q009C006C0015006E2Q008A016E00073Q00123E006F005B022Q00122Q0070005C025Q006E0070000200122Q006F005D025Q006C006F000200122Q006F005A025Q006D0015006F4Q006F00073Q00122Q0070005E022Q00122Q0071005F023Q00BB006F007100020012B30070001B013Q00BB006D007000020012B30070005A023Q009C006E001500702Q008A017000073Q00123E00710060022Q00122Q00720061025Q00700072000200122Q00710062025Q006E0071000200122Q0071005A025Q006F001500714Q007100073Q00122Q00720063022Q00122Q00730064023Q00BB0071007300020012B300720071013Q00BB006F007200020012E800720065025Q0070001500724Q0072006C6Q00733Q00064Q007400073Q00122Q00750066022Q00122Q00760067025Q0074007600024Q007500073Q00122Q00760068022Q00120C00770069025Q0075007700024Q0073007400754Q007400073Q00122Q0075006A022Q00122Q0076006B025Q0074007600024Q007500073Q00122Q0076006C022Q00122Q0077006D023Q00BB0075007700022Q00480073007400754Q007400073Q00122Q0075006E022Q00122Q0076006F025Q0074007600024Q007500016Q0073007400754Q007400073Q00122Q00750070022Q00122Q00760071023Q00BB00740076000200129901750072025Q0075001C00754Q0073007400754Q007400073Q00122Q00750073022Q00122Q00760074025Q00740076000200068401750026000100022Q008A012Q001C4Q008A012Q00354Q00900173007400754Q007400073Q00122Q00750075022Q00122Q00760076025Q0074007600022Q000A007500014Q00580073007400752Q00BB0070007300020012B300730077023Q009C0071007000732Q008A017300073Q00125B01740078022Q00122Q00750079025Q0073007500024Q0074001F3Q00122Q00750056022Q00068401760027000100012Q008A012Q001C4Q003100710076000100122Q00730077025Q0071007000734Q007300073Q00122Q0074007A022Q00122Q0075007B025Q0073007500024Q007400203Q00122Q00750056022Q00068401760028000100012Q008A012Q001C4Q003100710076000100122Q00730077025Q0071007000734Q007300073Q00122Q0074007C022Q00122Q0075007D025Q0073007500024Q007400223Q00122Q00750056022Q00068401760029000100012Q008A012Q001C4Q003100710076000100122Q00730077025Q0071007000734Q007300073Q00122Q0074007E022Q00122Q0075007F025Q0073007500024Q007400233Q00122Q00750080022Q0006840176002A000100012Q008A012Q001C4Q00AA01710076000100122Q00730081025Q0071007000734Q007300073Q00122Q00740082022Q00122Q00750083025Q00730075000200122Q00740084025Q0074001C00740006840175002B000100012Q008A012Q001C4Q00AA01710075000100122Q00730081025Q0071007000734Q007300073Q00122Q00740085022Q00122Q00750086025Q00730075000200122Q00740087025Q0074001C00740006840175002C000100012Q008A012Q001C4Q00B600710075000100122Q00730088025Q0071007000734Q007300073Q00122Q00740089022Q00122Q0075008A025Q00730075000200122Q0074008B022Q00122Q0075008C022Q00122Q0076008D023Q00570076001C00760006840177002D000100012Q008A012Q001C4Q003100710077000100122Q00730077025Q0071007000734Q007300073Q00122Q0074008E022Q00122Q0075008F025Q0073007500024Q0074001E3Q00122Q00750056022Q0006840176002E000100012Q008A012Q001C4Q00B600710076000100122Q00730088025Q0071007000734Q007300073Q00122Q00740090022Q00122Q00750091025Q00730075000200122Q00740056022Q00122Q00750092022Q00122Q00760093023Q00570076001C00760006840177002F000100012Q008A012Q001C4Q00B600710077000100122Q00730088025Q0071007000734Q007300073Q00122Q00740094022Q00122Q00750095025Q00730075000200122Q0074008A3Q00122Q00750096022Q00122Q00760097023Q00570076001C007600068401770030000100012Q008A012Q001C4Q00AA01710077000100122Q00730081025Q0071007000734Q007300073Q00122Q00740098022Q00122Q00750099025Q00730075000200122Q0074009A025Q0074001C007400068401750031000100012Q008A012Q001C4Q00AA01710075000100122Q00730081025Q0071007000734Q007300073Q00122Q0074009B022Q00122Q0075009C025Q00730075000200122Q0074009D025Q0074001C007400068401750032000100012Q008A012Q001C4Q00AA01710075000100122Q00730081025Q0071007000734Q007300073Q00122Q0074009E022Q00122Q0075009F025Q00730075000200122Q007400A0025Q0074001C007400068401750033000100012Q008A012Q001C4Q00AA01710075000100122Q00730081025Q0071007000734Q007300073Q00122Q007400A1022Q00122Q007500A2025Q00730075000200122Q007400A3025Q0074001C007400068401750034000100012Q008A012Q001C4Q00AA01710075000100122Q00730081025Q0071007000734Q007300073Q00122Q007400A4022Q00122Q007500A5025Q00730075000200122Q007400A6025Q0074001C007400068401750035000100012Q008A012Q001C4Q00B600710075000100122Q00730088025Q0071007000734Q007300073Q00122Q007400A7022Q00122Q007500A8025Q00730075000200122Q00740059022Q00122Q00750092022Q00122Q007600A9023Q00570076001C007600068401770036000100012Q008A012Q001C4Q00B600710077000100122Q00730088025Q0071007000734Q007300073Q00122Q007400AA022Q00122Q007500AB025Q00730075000200122Q00740056022Q00122Q0075008B022Q00122Q007600AC023Q00570076001C007600068401770037000100012Q008A012Q001C4Q00920171007700010012E800730065025Q0071001500734Q0073006C6Q00743Q00044Q007500073Q00122Q007600AD022Q00122Q007700AE025Q0075007700024Q007600073Q00122Q007700AF022Q00120C007800B0025Q0076007800024Q0074007500764Q007500073Q00122Q007600B1022Q00122Q007700B2025Q0075007700024Q007600073Q00122Q007700B3022Q00122Q007800B4023Q00BB0076007800022Q00480074007500764Q007500073Q00122Q007600B5022Q00122Q007700B6025Q0075007700024Q00768Q0074007500764Q007500073Q00122Q007600B7022Q00122Q007700B8023Q00BB0075007700022Q001D017600016Q0074007500764Q00710074000200122Q00740081025Q0072007100744Q007400073Q00122Q007500B9022Q00122Q007600BA025Q00740076000200122Q007500BB023Q00570075001C007500068401760038000100012Q008A012Q001C4Q00AA01720076000100122Q00740081025Q0072007100744Q007400073Q00122Q007500BC022Q00122Q007600BD025Q00740076000200122Q007500BE025Q0075001C007500068401760039000100012Q008A012Q001C4Q00B600720076000100122Q00740088025Q0072007100744Q007400073Q00122Q007500BF022Q00122Q007600C0025Q00740076000200122Q0075005A012Q00122Q007600733Q00122Q007700C1023Q00570077001C00770006840178003A000100012Q008A012Q001C4Q00B600720078000100122Q00740088025Q0072007100744Q007400073Q00122Q007500C2022Q00122Q007600C3025Q00740076000200122Q007500153Q00122Q007600C4022Q00122Q007700C5023Q00570077001C00770006840178003B000100012Q008A012Q001C4Q003100720078000100122Q00740077025Q0072007100744Q007400073Q00122Q007500C6022Q00122Q007600C7025Q0074007600024Q007500243Q00122Q00760056022Q0006840177003C000100012Q008A012Q001C4Q00B600720077000100122Q00740088025Q0072007100744Q007400073Q00122Q007500C8022Q00122Q007600C9025Q00740076000200122Q007500CA022Q00122Q007600CB022Q00122Q007700CC023Q00570077001C00770006840178003D000100012Q008A012Q001C4Q00920172007800010012E800740065025Q0072001500744Q0074006C6Q00753Q00064Q007600073Q00122Q007700CD022Q00122Q007800CE025Q0076007800024Q007700073Q00122Q007800CF022Q00120C007900D0025Q0077007900024Q0075007600774Q007600073Q00122Q007700D1022Q00122Q007800D2025Q0076007800024Q007700073Q00122Q007800D3022Q00122Q007900D4023Q00BB0077007900022Q00480075007600774Q007600073Q00122Q007700D5022Q00122Q007800D6025Q0076007800024Q007700016Q0075007600774Q007600073Q00122Q007700D7022Q00122Q007800D8023Q00BB007600780002001299017700D9025Q0077001C00774Q0075007600774Q007600073Q00122Q007700DA022Q00122Q007800DB025Q0076007800020006840177003E000100012Q008A012Q001C4Q00900175007600774Q007600073Q00122Q007700DC022Q00122Q007800DD025Q0076007800022Q001D017700016Q0075007600774Q00720075000200122Q00750081025Q0073007200754Q007500073Q00122Q007600DE022Q00122Q007700DF025Q00750077000200122Q007600E0023Q00570076001C00760006840177003F000100012Q008A012Q001C4Q00B600730077000100122Q00750088025Q0073007200754Q007500073Q00122Q007600E1022Q00122Q007700E2025Q00750077000200122Q0076008B022Q00122Q0077008C022Q00122Q007800E3023Q00570078001C007800068401790040000100012Q008A012Q001C4Q003100730079000100122Q00750077025Q0073007200754Q007500073Q00122Q007600E4022Q00122Q007700E5025Q0075007700024Q0076001E3Q00122Q00770059022Q00068401780041000100012Q008A012Q001C4Q003100730078000100122Q00750077025Q0073007200754Q007500073Q00122Q007600E6022Q00122Q007700E7025Q0075007700024Q007600223Q00122Q00770056022Q00068401780042000100012Q008A012Q001C4Q00B600730078000100122Q00750088025Q0073007200754Q007500073Q00122Q007600E8022Q00122Q007700E9025Q00750077000200122Q00760056022Q00122Q0077008A3Q00122Q007800EA023Q00570078001C007800068401790043000100012Q008A012Q001C4Q00AA01730079000100122Q00750081025Q0073007200754Q007500073Q00122Q007600EB022Q00122Q007700EC025Q00750077000200122Q007600ED025Q0076001C007600068401770044000100012Q008A012Q001C4Q00AA01730077000100122Q00750081025Q0073007200754Q007500073Q00122Q007600EE022Q00122Q007700EF025Q00750077000200122Q007600F0025Q0076001C007600068401770045000100012Q008A012Q001C4Q00AA01730077000100122Q00750081025Q0073007200754Q007500073Q00122Q007600F1022Q00122Q007700F2025Q00750077000200122Q007600F3025Q0076001C007600068401770046000100012Q008A012Q001C4Q00AA01730077000100122Q00750081025Q0073007200754Q007500073Q00122Q007600F4022Q00122Q007700F5025Q00750077000200122Q007600F6025Q0076001C007600068401770047000100012Q008A012Q001C4Q00AA01730077000100122Q00750081025Q0073007200754Q007500073Q00122Q007600F7022Q00122Q007700F8025Q00750077000200122Q007600F9025Q0076001C007600068401770048000100012Q008A012Q001C4Q003100730077000100122Q00750077025Q0073007200754Q007500073Q00122Q007600FA022Q00122Q007700FB025Q0075007700024Q007600203Q00122Q00770080022Q00068401780049000100012Q008A012Q001C4Q00B600730078000100122Q00750088025Q0073007200754Q007500073Q00122Q007600FC022Q00122Q007700FD025Q00750077000200122Q007600153Q00122Q00770052012Q00122Q007800FE023Q00570078001C00780006840179004A000100012Q008A012Q001C4Q00AA01730079000100122Q00750081025Q0073007200754Q007500073Q00122Q007600FF022Q00122Q00772Q00035Q00750077000200122Q00760001035Q0076001C00760006840177004B000100012Q008A012Q001C4Q00920173007700010012E800750065025Q0073001500754Q0075006D6Q00763Q00064Q007700073Q00122Q00780002032Q00122Q0079002Q035Q0077007900024Q007800073Q00122Q00790004032Q00120C007A0005035Q0078007A00024Q0076007700784Q007700073Q00122Q00780006032Q00122Q00790007035Q0077007900024Q007800073Q00122Q00790008032Q00122Q007A0009033Q00BB0078007A00022Q00480076007700784Q007700073Q00122Q0078000A032Q00122Q0079000B035Q0077007900024Q007800016Q0076007700784Q007700073Q00122Q0078000C032Q00122Q0079000D033Q00BB0077007900020012990178000E035Q0078001C00784Q0076007700784Q007700073Q00122Q0078000F032Q00122Q00790010035Q0077007900020006840178004C000100012Q008A012Q001C4Q00900176007700784Q007700073Q00122Q00780011032Q00122Q00790012035Q0077007900022Q000A007800014Q00580076007700782Q00BB0073007600020012B300760077023Q009C0074007300762Q008A017600073Q00125B01770013032Q00122Q00780014035Q0076007800024Q007700253Q00122Q00780056022Q0006840179004D000100012Q008A012Q001C4Q003100740079000100122Q00760077025Q0074007300764Q007600073Q00122Q00770015032Q00122Q00780016035Q0076007800024Q007700263Q00122Q00780056022Q0006840179004E000100012Q008A012Q001C4Q003100740079000100122Q00760077025Q0074007300764Q007600073Q00122Q00770017032Q00122Q00780018035Q0076007800024Q0077001E3Q00122Q00780056022Q0006840179004F000100012Q008A012Q001C4Q003100740079000100122Q00760077025Q0074007300764Q007600073Q00122Q00770019032Q00122Q0078001A035Q0076007800024Q0077001E3Q00122Q0078009C3Q00068401790050000100012Q008A012Q001C4Q00B600740079000100122Q00760088025Q0074007300764Q007600073Q00122Q0077001B032Q00122Q0078001C035Q00760078000200122Q007700153Q00122Q0078008A3Q00122Q0079001D033Q00570079001C0079000684017A0051000100012Q008A012Q001C4Q00B60074007A000100122Q00760088025Q0074007300764Q007600073Q00122Q0077001E032Q00122Q0078001F035Q00760078000200122Q007700153Q00122Q0078008A3Q00122Q00790020033Q00570079001C0079000684017A0052000100012Q008A012Q001C4Q00AA0174007A000100122Q00760081025Q0074007300764Q007600073Q00122Q00770021032Q00122Q00780022035Q00760078000200122Q00770023035Q0077001C007700068401780053000100012Q008A012Q001C4Q00920174007800010012E800760065025Q0074001500764Q0076006D6Q00773Q00064Q007800073Q00122Q00790024032Q00122Q007A0025035Q0078007A00024Q007900073Q00122Q007A0026032Q00120C007B0027035Q0079007B00024Q0077007800794Q007800073Q00122Q00790028032Q00122Q007A0029035Q0078007A00024Q007900073Q00122Q007A002A032Q00122Q007B002B033Q00BB0079007B00022Q00480077007800794Q007800073Q00122Q0079002C032Q00122Q007A002D035Q0078007A00024Q007900016Q0077007800794Q007800073Q00122Q0079002E032Q00122Q007A002F033Q00BB0078007A000200129901790030035Q0079001C00794Q0077007800794Q007800073Q00122Q00790031032Q00122Q007A0032035Q0078007A000200068401790054000100012Q008A012Q001C4Q00900177007800794Q007800073Q00122Q00790033032Q00122Q007A0034035Q0078007A00022Q001D017900016Q0077007800794Q00740077000200122Q00770081025Q0075007400774Q007700073Q00122Q00780035032Q00122Q00790036035Q00770079000200122Q00780037033Q00570078001C007800068401790055000100012Q008A012Q001C4Q00AA01750079000100122Q00770081025Q0075007400774Q007700073Q00122Q00780038032Q00122Q00790039035Q00770079000200122Q0078003A035Q0078001C007800068401790056000100012Q008A012Q001C4Q00AA01750079000100122Q00770081025Q0075007400774Q007700073Q00122Q0078003B032Q00122Q0079003C035Q00770079000200122Q0078003D035Q0078001C007800068401790057000100012Q008A012Q001C4Q00AA01750079000100122Q00770081025Q0075007400774Q007700073Q00122Q0078003E032Q00122Q0079003F035Q00770079000200122Q00780040035Q0078001C007800068401790058000100012Q008A012Q001C4Q00AA01750079000100122Q00770081025Q0075007400774Q007700073Q00122Q00780041032Q00122Q00790042035Q00770079000200122Q00780043035Q0078001C007800068401790059000100012Q008A012Q001C4Q00AA01750079000100122Q00770081025Q0075007400774Q007700073Q00122Q00780044032Q00122Q00790045035Q00770079000200122Q00780046035Q0078001C00780006840179005A000100012Q008A012Q001C4Q00AA01750079000100122Q00770081025Q0075007400774Q007700073Q00122Q00780047032Q00122Q00790048035Q00770079000200122Q00780049035Q0078001C00780006840179005B000100012Q008A012Q001C4Q00AA01750079000100122Q00770081025Q0075007400774Q007700073Q00122Q0078004A032Q00122Q0079004B035Q00770079000200122Q0078004C035Q0078001C00780006840179005C000100012Q008A012Q001C4Q00AA01750079000100122Q00770081025Q0075007400774Q007700073Q00122Q0078004D032Q00122Q0079004E035Q00770079000200122Q0078004F035Q0078001C00780006840179005D000100012Q008A012Q001C4Q00B600750079000100122Q00770088025Q0075007400774Q007700073Q00122Q00780050032Q00122Q00790051035Q00770079000200122Q00780052032Q00122Q00790096022Q00122Q007A0053033Q0057007A001C007A000684017B005E000100012Q008A012Q001C4Q00AA0175007B000100122Q00770081025Q0075007400774Q007700073Q00122Q00780054032Q00122Q00790055035Q00770079000200122Q00780056035Q0078001C00780006840179005F000100012Q008A012Q001C4Q00920175007900010012E800770065025Q0075001500774Q0077006D6Q00783Q00044Q007900073Q00122Q007A0057032Q00122Q007B0058035Q0079007B00024Q007A00073Q00122Q007B0059032Q00120C007C005A035Q007A007C00024Q00780079007A4Q007900073Q00122Q007A005B032Q00122Q007B005C035Q0079007B00024Q007A00073Q00122Q007B005D032Q00122Q007C005E033Q00BB007A007C00022Q004800780079007A4Q007900073Q00122Q007A005F032Q00122Q007B0060035Q0079007B00024Q007A8Q00780079007A4Q007900073Q00122Q007A0061032Q00122Q007B0062033Q00BB0079007B00022Q001D017A00016Q00780079007A4Q00750078000200122Q00780081025Q0076007500784Q007800073Q00122Q00790063032Q00122Q007A0064035Q0078007A000200122Q00790065033Q00570079001C0079000684017A0060000100012Q008A012Q001C4Q00AA0176007A000100122Q00780081025Q0076007500784Q007800073Q00122Q00790066032Q00122Q007A0067035Q0078007A000200122Q00790068035Q0079001C0079000684017A0061000100012Q008A012Q001C4Q00B60076007A000100122Q00780088025Q0076007500784Q007800073Q00122Q00790069032Q00122Q007A006A035Q0078007A000200122Q007900993Q00122Q007A008A3Q00122Q007B006B033Q0057007B001C007B000684017C0062000100012Q008A012Q001C4Q00AA0176007C000100122Q00780081025Q0076007500784Q007800073Q00122Q0079006C032Q00122Q007A006D035Q0078007A000200122Q0079006E035Q0079001C0079000684017A0063000100012Q008A012Q001C4Q00AA0176007A000100122Q00780081025Q0076007500784Q007800073Q00122Q0079006F032Q00122Q007A0070035Q0078007A000200122Q00790071035Q0079001C0079000684017A0064000100012Q008A012Q001C4Q00AA0176007A000100122Q00780081025Q0076007500784Q007800073Q00122Q00790072032Q00122Q007A0073035Q0078007A000200122Q00790074035Q0079001C0079000684017A0065000100012Q008A012Q001C4Q00AA0176007A000100122Q00780081025Q0076007500784Q007800073Q00122Q00790075032Q00122Q007A0076035Q0078007A000200122Q00790077035Q0079001C0079000684017A0066000100012Q008A012Q001C4Q00AA0176007A000100122Q00780081025Q0076007500784Q007800073Q00122Q00790078032Q00122Q007A0079035Q0078007A000200122Q0079007A035Q0079001C0079000684017A0067000100012Q008A012Q001C4Q00AA0176007A000100122Q00780081025Q0076007500784Q007800073Q00122Q0079007B032Q00122Q007A007C035Q0078007A000200122Q0079007D035Q0079001C0079000684017A0068000100012Q008A012Q001C4Q00B60076007A000100122Q00780088025Q0076007500784Q007800073Q00122Q0079007E032Q00122Q007A007F035Q0078007A000200122Q00790055012Q00122Q007A0080032Q00122Q007B0081033Q0057007B001C007B000684017C0069000100012Q008A012Q001C4Q00920176007C00010012E800780065025Q0076001500784Q0078006E6Q00793Q00044Q007A00073Q00122Q007B0082032Q00122Q007C0083035Q007A007C00024Q007B00073Q00122Q007C0084032Q00120C007D0085035Q007B007D00024Q0079007A007B4Q007A00073Q00122Q007B0086032Q00122Q007C0087035Q007A007C00024Q007B00073Q00122Q007C0088032Q00122Q007D0089033Q00BB007B007D00022Q00480079007A007B4Q007A00073Q00122Q007B008A032Q00122Q007C008B035Q007A007C00024Q007B8Q0079007A007B4Q007A00073Q00122Q007B008C032Q00122Q007C008D033Q00BB007A007C00022Q001D017B00016Q0079007A007B4Q00760079000200122Q00790081025Q0077007600794Q007900073Q00122Q007A008E032Q00122Q007B008F035Q0079007B000200122Q007A0090033Q0057007A001C007A000684017B006A000100012Q008A012Q001C4Q00B60077007B000100122Q00790088025Q0077007600794Q007900073Q00122Q007A0091032Q00122Q007B0092035Q0079007B000200122Q007A0093032Q00122Q007B0094032Q00122Q007C0095033Q0057007C001C007C000684017D006B000100012Q008A012Q001C4Q00AA0177007D000100122Q00790081025Q0077007600794Q007900073Q00122Q007A0096032Q00122Q007B0097035Q0079007B000200122Q007A0098035Q007A001C007A000684017B006C000100022Q008A012Q001C4Q008A012Q00394Q00310077007B000100122Q00790077025Q0077007600794Q007900073Q00122Q007A0099032Q00122Q007B009A035Q0079007B00024Q007A00213Q00122Q007B0056022Q000684017C006D000100012Q008A012Q001C4Q00B60077007C000100122Q00790088025Q0077007600794Q007900073Q00122Q007A009B032Q00122Q007B009C035Q0079007B000200122Q007A009D032Q00122Q007B009E032Q00122Q007C009F033Q0057007C001C007C000684017D006E000100012Q008A012Q001C4Q00AA0177007D000100122Q00790081025Q0077007600794Q007900073Q00122Q007A00A0032Q00122Q007B00A1035Q0079007B000200122Q007A00A2035Q007A001C007A000684017B006F000100012Q008A012Q001C4Q00AA0177007B000100122Q00790081025Q0077007600794Q007900073Q00122Q007A00A3032Q00122Q007B00A4035Q0079007B000200122Q007A00A5035Q007A001C007A000684017B0070000100012Q008A012Q001C4Q00AA0177007B000100122Q00790081025Q0077007600794Q007900073Q00122Q007A00A6032Q00122Q007B00A7035Q0079007B000200122Q007A00A8035Q007A001C007A000684017B0071000100012Q008A012Q001C4Q00920177007B00010012E800790065025Q0077001500794Q0079006E6Q007A3Q00044Q007B00073Q00122Q007C00A9032Q00122Q007D00AA035Q007B007D00024Q007C00073Q00122Q007D00AB032Q00120C007E00AC035Q007C007E00024Q007A007B007C4Q007B00073Q00122Q007C00AD032Q00122Q007D00AE035Q007B007D00024Q007C00073Q00122Q007D00AF032Q00122Q007E00B0033Q00BB007C007E00022Q0048007A007B007C4Q007B00073Q00122Q007C00B1032Q00122Q007D00B2035Q007B007D00024Q007C8Q007A007B007C4Q007B00073Q00122Q007C00B3032Q00122Q007D00B4033Q00BB007B007D00022Q001D017C00016Q007A007B007C4Q0077007A000200122Q007A0081025Q00780077007A4Q007A00073Q00122Q007B00B5032Q00122Q007C00B6035Q007A007C000200122Q007B00B7033Q0057007B001C007B000684017C0072000100022Q008A012Q001C4Q008A012Q003A4Q00310078007C000100122Q007A0077025Q00780077007A4Q007A00073Q00122Q007B00B8032Q00122Q007C00B9035Q007A007C00024Q007B00213Q00122Q007C0080022Q000684017D0073000100012Q008A012Q001C4Q00B60078007D000100122Q007A0088025Q00780077007A4Q007A00073Q00122Q007B00BA032Q00122Q007C00BB035Q007A007C000200122Q007B008B022Q00122Q007C0048012Q00122Q007D00BC033Q0057007D001C007D000684017E0074000100012Q008A012Q001C4Q00AA0178007E000100122Q007A0081025Q00780077007A4Q007A00073Q00122Q007B00BD032Q00122Q007C00BE035Q007A007C000200122Q007B00BF035Q007B001C007B000684017C0075000100022Q008A012Q001C4Q008A012Q00694Q00920178007C00010012E8007A0065025Q00780015007A4Q007A006F6Q007B3Q00044Q007C00073Q00122Q007D00C0032Q00122Q007E00C1035Q007C007E00024Q007D00073Q00122Q007E00C2032Q00120C007F00C3035Q007D007F00024Q007B007C007D4Q007C00073Q00122Q007D00C4032Q00122Q007E00C5035Q007C007E00024Q007D00073Q00122Q007E00C6032Q00122Q007F00C7033Q00BB007D007F00022Q0048007B007C007D4Q007C00073Q00122Q007D00C8032Q00122Q007E00C9035Q007C007E00024Q007D8Q007B007C007D4Q007C00073Q00122Q007D00CA032Q00122Q007E00CB033Q00BB007C007E00022Q001D017D00016Q007B007C007D4Q0078007B000200122Q007B0081025Q00790078007B4Q007B00073Q00122Q007C00CC032Q00122Q007D00CD035Q007B007D000200122Q007C00CE033Q0057007C001C007C000684017D0076000100012Q008A012Q001C4Q00AA0179007D000100122Q007B0081025Q00790078007B4Q007B00073Q00122Q007C00CF032Q00122Q007D00D0035Q007B007D000200122Q007C00D1035Q007C001C007C000684017D0077000100012Q008A012Q001C4Q00AA0179007D000100122Q007B0081025Q00790078007B4Q007B00073Q00122Q007C00D2032Q00122Q007D00D3035Q007B007D000200122Q007C00D4035Q007C001C007C000684017D0078000100012Q008A012Q001C4Q00AA0179007D000100122Q007B0081025Q00790078007B4Q007B00073Q00122Q007C00D5032Q00122Q007D00D6035Q007B007D000200122Q007C00D7035Q007C001C007C000684017D0079000100012Q008A012Q001C4Q00B60079007D000100122Q007B0088025Q00790078007B4Q007B00073Q00122Q007C00D8032Q00122Q007D00D9035Q007B007D000200122Q007C0059022Q00122Q007D00DA032Q00122Q007E00DB033Q0057007E001C007E000684017F007A000100012Q008A012Q001C4Q00AA0179007F000100122Q007B0081025Q00790078007B4Q007B00073Q00122Q007C00DC032Q00122Q007D00DD035Q007B007D000200122Q007C00DE035Q007C001C007C000684017D007B000100012Q008A012Q001C4Q00AA0179007D000100122Q007B0081025Q00790078007B4Q007B00073Q00122Q007C00DF032Q00122Q007D00E0035Q007B007D000200122Q007C00E1035Q007C001C007C000684017D007C000100012Q008A012Q001C4Q00170079007D000100122Q00790056025Q007A5Q00122Q007B00E2035Q007C00276Q007B0002007D00044Q00100C010012B300800040023Q00570080007F00802Q0058007A007E00800006EC007B000D0C010002000476012Q000D0C010012B3007B0056022Q0012E8007E0065025Q007C0015007E4Q007E006F6Q007F3Q00044Q008000073Q00122Q008100E3032Q00122Q008200E4035Q0080008200024Q008100073Q00122Q008200E5032Q00120C008300E6035Q0081008300024Q007F008000814Q008000073Q00122Q008100E7032Q00122Q008200E8035Q0080008200024Q008100073Q00122Q008200E9032Q00122Q008300EA033Q00BB0081008300022Q0048007F008000814Q008000073Q00122Q008100EB032Q00122Q008200EC035Q0080008200024Q00818Q007F008000814Q008000073Q00122Q008100ED032Q00122Q008200EE033Q00BB0080008200022Q000A008100014Q0058007F008000812Q00BB007C007F00020012B3007F0077023Q009C007D007C007F2Q008A017F00073Q00125B018000EF032Q00122Q008100F0035Q007F008100024Q0080007A3Q00122Q00810056022Q0006840182007D000100012Q008A012Q00794Q0031007D0082000100122Q007F00F1035Q007D007C007F4Q007F00073Q00122Q008000F2032Q00122Q008100F3035Q007F008100024Q008000073Q00122Q008100F4032Q0012B3008200F5033Q00BB0080008200020006840181007E000100042Q008A012Q00274Q008A012Q00794Q008A012Q00134Q008A012Q00074Q0031007D0081000100122Q007F0077025Q007D007C007F4Q007F00073Q00122Q008000F6032Q00122Q008100F7035Q007F008100024Q008000283Q00122Q00810056022Q0006840182007F000100012Q008A012Q007B4Q0031007D0082000100122Q007F00F1035Q007D007C007F4Q007F00073Q00122Q008000F8032Q00122Q008100F9035Q007F008100024Q008000073Q00122Q008100FA032Q0012B3008200FB033Q00BB00800082000200068401810080000100052Q008A012Q00284Q008A012Q007B4Q008A012Q000E4Q008A012Q00074Q008A012Q00134Q0092017D008100010012E8007F0065025Q007D0015007F4Q007F006F6Q00803Q00044Q008100073Q00122Q008200FC032Q00122Q008300FD035Q0081008300024Q008200073Q00122Q008300FE032Q00120C008400FF035Q0082008400024Q0080008100824Q008100073Q00122Q00822Q00042Q00122Q00830001045Q0081008300024Q008200073Q00122Q00830002042Q00122Q00840003043Q00BB0082008400022Q00480080008100824Q008100073Q00122Q0082002Q042Q00122Q00830005045Q0081008300024Q00828Q0080008100824Q008100073Q00122Q00820006042Q00122Q00830007043Q00BB0081008300022Q000A008200014Q00580080008100822Q00BB007D00800002000684017E0081000100042Q008A012Q00074Q008A012Q00094Q008A012Q00104Q008A012Q001C3Q000684017F0082000100042Q008A012Q00074Q008A012Q00094Q008A012Q00104Q008A012Q001C3Q001218008200F1035Q0080007D00824Q008200073Q00122Q00830008042Q00122Q00840009045Q0082008400024Q008300073Q00122Q0084000A042Q00122Q0085000B045Q0083008500022Q008A0184007E4Q003100800084000100122Q008200F1035Q0080007D00824Q008200073Q00122Q0083000C042Q00122Q0084000D045Q0082008400024Q008300073Q00122Q0084000E042Q0012B30085000F043Q00BB0083008500022Q008A0184007F4Q00920180008400012Q008A0180002B3Q0012B300810010043Q00570081000D00810012B300830011043Q009C00810081008300068401830083000100072Q008A012Q00294Q008A012Q001C4Q008A012Q00134Q008A012Q00074Q008A012Q00414Q008A012Q003A4Q008A012Q00394Q001A018100836Q00803Q00014Q0080002B3Q00122Q00810012045Q00810013008100122Q00830011045Q00810081008300068401830084000100032Q008A012Q00294Q008A012Q001C4Q008A012Q00124Q001A018100836Q00803Q00014Q0080002B3Q00122Q00810013045Q0081000A008100122Q00830011045Q00810081008300068401830085000100042Q008A012Q00334Q008A012Q00634Q008A012Q00664Q008A012Q00354Q001A018100836Q00803Q00014Q0080002B3Q00122Q00810014045Q0081000C008100122Q00830011045Q00810081008300068401830086000100052Q008A012Q00294Q008A012Q001C4Q008A012Q00134Q008A012Q00074Q008A012Q00684Q0087018100836Q00803Q00014Q008000073Q00122Q00810015042Q00122Q00820016045Q00800082000200122Q00830017045Q0081000C00834Q008300803Q00122Q008400493Q0012B300850018043Q00570084008400850012B300850019043Q00570084008400850012B30085001A043Q00570084008400850012B300850080023Q007B018400840085000684018500870001001E2Q008A012Q00294Q008A012Q000E4Q008A012Q004C4Q008A012Q001C4Q008A012Q00134Q008A012Q00074Q008A012Q00444Q008A012Q00424Q008A012Q00354Q008A012Q00364Q008A012Q00534Q008A012Q00514Q008A012Q000D4Q008A012Q00544Q008A012Q00374Q008A012Q001D4Q008A012Q005F4Q008A012Q00604Q008A012Q00614Q008A012Q00624Q008A012Q000A4Q008A012Q00674Q008A012Q00344Q008A012Q002C4Q008A012Q00644Q008A012Q00434Q008A012Q00654Q008A012Q00494Q008A012Q00484Q008A012Q00464Q00920181008500012Q008A0181002B3Q0012B30082001B043Q00570082000C00820012B300840011043Q009C00820082008400068401840088000100152Q008A012Q00294Q008A012Q006B4Q008A012Q001C4Q008A012Q000F4Q008A012Q00074Q008A012Q00134Q008A012Q00444Q008A012Q00164Q008A012Q003E4Q008A012Q00484Q008A012Q003D4Q008A012Q000A4Q008A012Q00454Q008A012Q003F4Q008A012Q000E4Q008A012Q00424Q008A012Q00404Q008A012Q001A4Q008A012Q000D4Q008A012Q00474Q008A012Q00434Q00FB008200844Q005D00813Q00010012B30083001C043Q009C00810015008300068401830089000100122Q008A012Q00294Q008A012Q00354Q008A012Q00364Q008A012Q00374Q008A012Q00694Q008A012Q000C4Q008A012Q00804Q008A012Q005E4Q008A012Q002A4Q008A012Q002D4Q008A012Q00344Q008A012Q00334Q008A012Q00324Q008A012Q00314Q008A012Q000F4Q008A012Q002F4Q008A012Q000E4Q008A012Q00304Q00A601810083000100122Q0081001D042Q00122Q008200013Q00122Q0083001E045Q0082008200834Q008300073Q00122Q0084001F042Q00122Q00850020045Q00830085000200122Q00840021043Q00570084000900842Q00FB008200844Q005D00813Q00012Q0043012Q00013Q008A3Q00043Q00026Q00F041028Q00026Q00F03F027Q004002183Q00206000023Q000100202Q0001000100016Q00023Q00122Q000200023Q00122Q000300033Q000E0B0102000900013Q000476012Q00090001000E430002001600010001000476012Q001600010020E400043Q00040020E400050001000400060E0104000E00010005000476012Q000E00012Q007B0102000200032Q002Q01063Q00040020880106000600044Q00070001000500202Q00070007000400202Q0003000300044Q000100078Q00063Q00044Q000500012Q0085010200024Q0043012Q00017Q00023Q00026Q00F03F026Q00704002264Q005300025Q00122Q000300016Q00045Q00122Q000500013Q00042Q0003002100012Q00F800076Q0024010800026Q000900016Q000A00026Q000B00036Q000C00046Q000D8Q000E00063Q00202Q000F000600014Q000C000F6Q000B3Q00022Q00F8000C00034Q0091000D00046Q000E00016Q000F00016Q000F0006000F00102Q000F0001000F4Q001000016Q00100006001000102Q00100001001000202Q0010001000014Q000D00104Q0032010C6Q0086010A3Q00020020E4000A000A00022Q00AA0009000A4Q005D00073Q00010004FF0003000500012Q00F8000300054Q008A010400024Q0095010300044Q008900036Q0043012Q00017Q00043Q0003043Q0067616D6503073Q00482Q747047657403483Q002BD93ED5EF798265D7FD34832DCCE82BD828D0EF26DF29CAF237C824D1B220C2278AFF2AC827CBE534D92C8AFF2AC827CBE56EC923D6E86CC02BCCF26CCE25D7F96CD8238BF036CC03053Q009C43AD4AA500093Q00124D012Q00013Q00206Q00024Q00025Q00122Q000300033Q00122Q000400046Q000200049Q009Q008Q00017Q00043Q0003043Q0067616D65030A3Q0047657453657276696365030B3Q00BDF92049EDA687C52158EA03063Q00C7EB90523D9800093Q00128B012Q00013Q00206Q00024Q000200013Q00122Q000300033Q00122Q000400046Q000200049Q0000029Q006Q00017Q00043Q00030E3Q0046696E6446697273744368696C64030A3Q0037ECB1BE81B2A30FE1BD03073Q00C77A8DD8D0CCDD03073Q0072657175697265000E4Q00F87Q0020DA5Q00014Q000200013Q00122Q000300023Q00122Q000400036Q000200049Q0000020006A93Q000D00013Q000476012Q000D000100123F000100044Q008A01026Q004C0001000200022Q007B000100024Q0043012Q00017Q00063Q00030E3Q0046696E6446697273744368696C6403073Q0080D214E574F3BE03063Q0096CDBD709018030A3Q000291B1640586151C209603083Q007045E4DF2C64E87103073Q007265717569726500164Q00F87Q00206C014Q00014Q000200013Q00122Q000300023Q00122Q000400036Q000200049Q00000200062Q0001000F00013Q000476012Q000F000100206400013Q00012Q003A010300013Q00122Q000400043Q00122Q000500056Q000300056Q00013Q00020006A90001001500013Q000476012Q0015000100123F000200064Q008A010300014Q004C0002000200022Q007B000200024Q0043012Q00017Q00083Q0003043Q007479706503063Q0067657468756903083Q00D20A09D0A27589DA03073Q00E6B47F67B3D61C03053Q007063612Q6C03153Q0046696E6446697273744368696C644F66436C612Q7303093Q009CA5105DB3F9E8B9A003073Q00AFCCC97124D68B00263Q001297012Q00013Q00122Q000100028Q000200024Q00015Q00122Q000200033Q00122Q000300046Q00010003000200064Q001100010001000476012Q0011000100123F3Q00053Q00123F000100024Q002A3Q000200010006A93Q001100013Q000476012Q001100010006A90001001100013Q000476012Q001100012Q00852Q0100023Q00123F3Q00053Q0006842Q013Q000100012Q00F88Q002A3Q000200010006A93Q001A00013Q000476012Q001A00010006A90001001A00013Q000476012Q001A00012Q00852Q0100024Q00F8000200013Q0006A90002002400013Q000476012Q002400012Q00F8000200013Q0020DA0002000200064Q00045Q00122Q000500073Q00122Q000600086Q000400066Q00023Q00022Q0085010200024Q0043012Q00013Q00013Q00043Q0003043Q0067616D65030A3Q004765745365727669636503073Q00AF0A4D43C354E903073Q0080EC653F26842100093Q00124D012Q00013Q00206Q00024Q00025Q00122Q000300033Q00122Q000400046Q000200049Q009Q008Q00017Q00013Q00026Q00F03F01093Q0006A93Q000700013Q000476012Q000700012Q00F800016Q00F800026Q00FC000200023Q0020220002000200012Q0058000100024Q0085012Q00024Q0043012Q00017Q00063Q0003053Q007063612Q6C03073Q0044726177696E672Q033Q006E657703073Q0056697369626C650100026Q00F03F01184Q00F800015Q0006240001000500010001000476012Q000500012Q00272Q0100014Q00852Q0100023Q00123F000100013Q00124D000200023Q00202Q0002000200034Q00038Q00010003000200062Q0001001500013Q000476012Q001500010006A90002001500013Q000476012Q001500010030520102000400052Q0063010300016Q000400016Q000400043Q00202Q0004000400064Q0003000400024Q000200024Q0027010300034Q0085010300024Q0043012Q00017Q000A3Q0003063Q00ADD401D8A14303063Q0030ECB876B9D8030A3Q00D7B45038DB19EAA8443503063Q005485DD3750AF03143Q0049734D6F75736542752Q746F6E5072652Q73656403043Q00456E756D030D3Q0055736572496E70757454797065030C3Q004D6F75736542752Q746F6E3203073Q004B6579436F646503093Q0049734B6579446F776E01224Q008200015Q00122Q000200013Q00122Q000300026Q00010003000200064Q000800010001000476012Q000800012Q000A000100014Q00852Q0100024Q00F800015Q0012B3000200033Q0012B3000300044Q00BB0001000300020006153Q001500010001000476012Q001500012Q00F8000100013Q00206400010001000500123F000300063Q0020290003000300070020290003000300082Q00952Q0100034Q008900015Q00123F000100063Q0020290001000100092Q0057000100013Q0006A90001001F00013Q000476012Q001F00012Q00F8000200013Q00206400020002000A2Q008A010400014Q0095010200044Q008900026Q000A00026Q0085010200024Q0043012Q00017Q00153Q0003043Q007479706503093Q00436865636B5465616D03083Q00BBF22AA5D355B2E903063Q003CDD8744C6A703053Q007063612Q6C2Q01030E3Q0046696E6446697273744368696C64030A3Q00CABCEC8264D6E2B9FD9103063Q00B98EDD98E322030A3Q007CC443FB653CFB5CC04503073Q009738A5379A2353030B3Q00894D03E1B24E04FAA94C0B03043Q008EC02365030B3Q00FF7B2FACF581AD02DF7A2703083Q0076B61549C387ECCC03043Q002B2E1F5703073Q009D685C7A20646D03043Q0080B4CADD03083Q00CBC3C6AFAA5D47ED03053Q0056616C7565034Q0001603Q0006A93Q000500013Q000476012Q000500012Q00F800015Q0006153Q000700010001000476012Q000700012Q000A00016Q00852Q0100024Q00F8000100013Q0006A90001002000013Q000476012Q0020000100123F000100014Q00C7000200013Q00202Q0002000200024Q0001000200024Q000200023Q00122Q000300033Q00122Q000400046Q00020004000200062Q0001002000010002000476012Q0020000100123F000100054Q0006010200013Q00202Q0002000200024Q00038Q00048Q00010004000200062Q0001002000013Q000476012Q0020000100260E0002002000010006000476012Q002000012Q000A000300014Q0085010300024Q00F800015Q0006A90001002A00013Q000476012Q002A00012Q00F800015Q0020DA0001000100074Q000300023Q00122Q000400083Q00122Q000500096Q000300056Q00013Q000200206400023Q00072Q003A010400023Q00122Q0005000A3Q00122Q0006000B6Q000400066Q00023Q00020006F20003003800010001000476012Q003800010020640003000100072Q003A010500023Q00122Q0006000C3Q00122Q0007000D6Q000500076Q00033Q00020006F20004004000010002000476012Q004000010020640004000200072Q003A010600023Q00122Q0007000E3Q00122Q0008000F6Q000600086Q00043Q00020006F20005004800010003000476012Q004800010020640005000300072Q003A010700023Q00122Q000800103Q00122Q000900116Q000700096Q00053Q00020006F20006005000010004000476012Q005000010020640006000400072Q003A010800023Q00122Q000900123Q00122Q000A00136Q0008000A6Q00063Q00020006A90005005D00013Q000476012Q005D00010006A90006005D00013Q000476012Q005D00010020290007000500140026A90107005D00010015000476012Q005D00010020290007000500140020290008000600140006150007005D00010008000476012Q005D00012Q000A000700014Q0085010700024Q000A00076Q0085010700024Q0043012Q00017Q000B3Q00030E3Q0046696E6446697273744368696C64030B3Q000C443ACC7417FA2B482AC603073Q009C4E2B5EB531712Q033Q0059A6EB03073Q00191288A4C36B2303053Q0056616C75652Q0103043Q00CC28A84B03083Q00D8884DC92F12DCA103063Q001EC82EDB1CD403073Q00E24D8C4BBA68BC01363Q0006243Q000400010001000476012Q000400012Q000A00016Q00852Q0100023Q00206400013Q00012Q003A01035Q00122Q000400023Q00122Q000500036Q000300056Q00013Q00020006A90001003300013Q000476012Q003300010020640002000100012Q003A01045Q00122Q000500043Q00122Q000600056Q000400066Q00023Q00020006A90002001900013Q000476012Q0019000100202900030002000600260E0003001900010007000476012Q001900012Q000A000300014Q0085010300023Q0020640003000100012Q003A01055Q00122Q000600083Q00122Q000700096Q000500076Q00033Q00020006A90003002600013Q000476012Q0026000100202900040003000600260E0004002600010007000476012Q002600012Q000A000400014Q0085010400023Q0020640004000100012Q003A01065Q00122Q0007000A3Q00122Q0008000B6Q000600086Q00043Q00020006A90004003300013Q000476012Q0033000100202900050004000600260E0005003300010007000476012Q003300012Q000A000500014Q0085010500024Q000A00026Q0085010200024Q0043012Q00017Q00043Q00030E3Q0046696E6446697273744368696C6403133Q009EFCF11D6D90E0F7006C96E0E30B7D98E7FE0B03053Q002FD9AEB05F0001103Q0006243Q000400010001000476012Q000400012Q000A00016Q00852Q0100023Q00206400013Q00012Q003A01035Q00122Q000400023Q00122Q000500036Q000300056Q00013Q000200260E0001000D00010004000476012Q000D00012Q00262Q016Q000A000100014Q00852Q0100024Q0043012Q00017Q00063Q00030E3Q0046696E6446697273744368696C64030B3Q009AD2721B97527E23BBC96503083Q0046D8BD1662D234180003053Q00F8D3AC84D803053Q00B3BABFC3E701163Q0006F20001000800013Q000476012Q0008000100206400013Q00012Q003A01035Q00122Q000400023Q00122Q000500036Q000300056Q00013Q00020026A92Q01001200010004000476012Q001200010020640002000100012Q003A01045Q00122Q000500053Q00122Q000600066Q000400066Q00023Q000200260E0002001300010004000476012Q001300012Q002601026Q000A000200014Q0085010200024Q0043012Q00017Q00073Q00030E3Q0046696E6446697273744368696C64030A3Q00DF102AC7DC1931C1D51B03043Q0084995F780003153Q0046696E6446697273744368696C644F66436C612Q73030A3Q0097BD1C2EF2FCA9B4BE0A03073Q00C0D1D26E4D97BA01183Q0006243Q000400010001000476012Q000400012Q000A00016Q00852Q0100023Q00206400013Q00012Q003A01035Q00122Q000400023Q00122Q000500036Q000300056Q00013Q000200260E0001001500010004000476012Q0015000100206400013Q00052Q003A01035Q00122Q000400063Q00122Q000500076Q000300056Q00013Q000200260E0001001500010004000476012Q001500012Q00262Q016Q000A000100014Q00852Q0100024Q0043012Q00017Q00053Q0003063Q00697061697273030B3Q004765744368696C6472656E2Q033Q0049734103043Q00D40C2DE503063Q00A4806342899F01173Q0006243Q000400010001000476012Q000400012Q00272Q0100014Q00852Q0100023Q00123F000100013Q00206400023Q00022Q00AA000200034Q004200013Q0003000476012Q001200010020640006000500032Q003A01085Q00122Q000900043Q00122Q000A00056Q0008000A6Q00063Q00020006A90006001200013Q000476012Q001200012Q0085010500023Q0006EC0001000900010002000476012Q000900012Q00272Q0100014Q00852Q0100024Q0043012Q00017Q000A3Q00030E3Q0046696E6446697273744368696C64030B3Q002286EDA7258FEFBB039DFA03043Q00DE60E98903053Q0098A1AA109A03073Q0090D9D3C77FE89303093Q00DE262C2DF4570F4BEA03083Q0024984F5E48B5256203083Q00746F6E756D62657203053Q0056616C7565028Q00012B3Q0006F20001000800013Q000476012Q0008000100206400013Q00012Q003A01035Q00122Q000400023Q00122Q000500036Q000300056Q00013Q00020006F20002001000010001000476012Q001000010020640002000100012Q003A01045Q00122Q000500043Q00122Q000600056Q000400066Q00023Q00020006F20003001800010001000476012Q001800010020640003000100012Q003A01055Q00122Q000600063Q00122Q000700076Q000500076Q00033Q00020006A90002001F00013Q000476012Q001F000100123F000400083Q0020290005000200092Q004C0004000200020006240004002000010001000476012Q002000010012B30004000A3Q0006A90003002700013Q000476012Q0027000100123F000500083Q0020290006000300092Q004C0005000200020006240005002800010001000476012Q002800010012B30005000A4Q007B0106000400052Q0085010600024Q0043012Q00017Q00073Q00026Q004E4003053Q007063612Q6C03043Q006D61746803053Q00636C616D70025Q00408F4002B81E85EB51B88E3F02CD5QCCDC3F000F3Q0012B33Q00013Q00123F000100023Q00068401023Q000100032Q00F88Q00F83Q00014Q008A017Q009900010002000100122Q000100033Q00202Q00010001000400202Q00023Q000500122Q000300063Q00122Q000400076Q000100046Q00019Q0000013Q00013Q00093Q00030E3Q0046696E6446697273744368696C6403073Q00F9DD5328D8CA4C03043Q005FB7B827030F3Q00863AF530519231A13EF3357D9407B803073Q0062D55F874634E003093Q00DAA2DD7614CEAAC77003053Q00349EC3A91703083Q00746F6E756D62657203083Q0047657456616C756500254Q00F87Q0006A93Q000A00013Q000476012Q000A00012Q00F87Q0020DA5Q00014Q000200013Q00122Q000300023Q00122Q000400036Q000200049Q0000020006F20001001200013Q000476012Q0012000100206400013Q00012Q003A010300013Q00122Q000400043Q00122Q000500056Q000300056Q00013Q00020006F20002001A00010001000476012Q001A00010020640002000100012Q003A010400013Q00122Q000500063Q00122Q000600076Q000400066Q00023Q00020006A90002002400013Q000476012Q0024000100123F000300083Q0020640004000200092Q00AA000400054Q008601033Q00020006240003002300010001000476012Q002300012Q00F8000300024Q007B000300024Q0043012Q00017Q00043Q00026Q005940023BDF4F8D976EA23F025Q00405F40025Q00408F4003113Q0006A93Q000B00013Q000476012Q000B00012Q00F800036Q00950003000100020006B00004000700010001000476012Q000700010012B3000400013Q00200F0004000400012Q002F0104000300040020220004000400022Q0085010400023Q0006B00003000E00010002000476012Q000E00010012B3000300033Q00200F0003000300042Q0085010300024Q0043012Q00017Q00213Q0003043Q006D61746803053Q00636C616D7002FCA9F1D24D62903F02FCA9F1D24D62503F029A5Q99B93F2Q033Q00657870026Q003240026Q00F03F03063Q00697061697273030A3Q00476574506C617965727303093Q00436861726163746572030E3Q0046696E6446697273744368696C6403103Q0052A93F75883A728F48B33D60B634699F03083Q00EB1ADC5214E6551B2Q033Q0049734103083Q00AAA0FAC74489B3FD03053Q0014E8C189A203083Q00506F736974696F6E03043Q00722Q6F7403043Q0030D0CAB203083Q001142BFA5C687EC7703073Q0003AEBD07CFE7FF03083Q00B16FCFCE739F888C03093Q0016841F1BC04769008503073Q003F65E97074B42F03073Q00566563746F723303043Q007A65726F03073Q006C617374506F7303093Q004D61676E6974756465025Q0080464003093Q00736D2Q6F746856656C03043Q004C65727000015E3Q00123F000100013Q0020290001000100020006B00002000500013Q000476012Q000500010012B3000200033Q0012B3000300043Q001247000400056Q00010004000200122Q000200013Q00202Q0002000200064Q000300013Q00202Q0003000300074Q00020002000200102Q00020008000200122Q000300096Q00045Q00202Q00040004000A4Q000400056Q00033Q000500044Q005B00012Q00F8000800013Q00060E0107005B00010008000476012Q005B000100202900080007000B0006F20009002000010008000476012Q0020000100206400090008000C2Q003A010B00023Q00122Q000C000D3Q00122Q000D000E6Q000B000D6Q00093Q00020006A90009005900013Q000476012Q00590001002064000A0009000F2Q003A010C00023Q00122Q000D00103Q00122Q000E00116Q000C000E6Q000A3Q00020006A9000A005900013Q000476012Q00590001002029000A000900122Q00F8000B00034Q0057000B000B00070006A9000B003200013Q000476012Q00320001002029000C000B001300060E010C004700010009000476012Q004700012Q00F8000C00034Q0067000D3Q00034Q000E00023Q00122Q000F00143Q00122Q001000156Q000E001000024Q000D000E00094Q000E00023Q00122Q000F00163Q00122Q001000176Q000E001000024Q000D000E000A4Q000E00023Q00122Q000F00183Q00122Q001000196Q000E0010000200122Q000F001A3Q00202Q000F000F001B4Q000D000E000F4Q000C0007000D00044Q005B0001002029000C000B001C2Q002Q010C000A000C0010B1010B001C000A002029000D000C001D002658010D00550001001E000476012Q005500012Q0051010D000C0001002040000E000B001F00202Q000E000E00204Q0010000D6Q001100026Q000E0011000200102Q000B001F000E00044Q005B000100123F000D001A3Q002029000D000D001B0010B1010B001F000D000476012Q005B00012Q00F8000A00033Q002054010A000700210006EC0003001400010002000476012Q001400012Q0043012Q00017Q000D3Q0003163Q00412Q73656D626C794C696E65617256656C6F6369747903073Q00566563746F723303043Q007A65726F03093Q00736D2Q6F746856656C030C3Q00F13AFA52CE33CF34EE1BEC2F03063Q0056A35B8D729803163Q006304677A2E5A047A72361343557D2E5A46587C39584203053Q005A336B141303093Q004D61676E6974756465025Q00C05740026Q00454002CD5QCCE43F026Q66D63F032C3Q0006A90001000500013Q000476012Q000500010020290003000100010006240003000700010001000476012Q0007000100123F000300023Q0020290003000300032Q00F800046Q0057000400043Q0006A90004000E00013Q000476012Q000E00010020290005000400040006240005001000010001000476012Q0010000100123F000500023Q0020290005000500032Q00F8000600013Q0012B3000700053Q0012B3000800064Q00BB0006000800020006150002001800010006000476012Q001800012Q0085010300023Q000476012Q001F00012Q00F8000600013Q0012B3000700073Q0012B3000800084Q00BB0006000800020006150002001F00010006000476012Q001F00012Q0085010500023Q002029000600030009000E0B010A002600010006000476012Q002600012Q002Q010600030005002029000600060009000E43000B002700010006000476012Q002700012Q0085010500023Q00202C01060003000C00202C01070005000D2Q007B0106000600072Q0085010600024Q0043012Q00017Q00153Q0003093Q004D61676E6974756465029A5Q99B93F03093Q00436861726163746572026Q00F03F030D3Q0043752Q72656E7443616D657261030E3Q0046696E6446697273744368696C6403073Q00A4F78BE02F88F403053Q005DED90E58F03043Q00372QE31103063Q0026759690796B03073Q001DB7EF2328A9FD03043Q005A4DDB8E028Q00026Q001440031A3Q0046696C74657244657363656E64616E7473496E7374616E63657303073Q005261796361737403083Q00496E7374616E6365030E3Q00497344657363656E64616E744F66030C3Q005472616E73706172656E637902CD5QCCEC3F030A3Q0043616E436F2Q6C696465036C4Q002Q010300013Q0020290004000300010026580104000600010002000476012Q000600012Q000A000400014Q0085010400024Q009D00046Q00F800055Q0006A90005001300013Q000476012Q001300012Q00F800055Q0020290005000500030006A90005001300013Q000476012Q001300012Q00FC000500043Q0020220005000500042Q00F800065Q0020290006000600032Q00580004000500062Q00F8000500013Q0020290005000500050006A90005001C00013Q000476012Q001C00012Q00FC000500043Q0020220005000500042Q00F8000600013Q0020290006000600052Q00580004000500062Q00F8000500013Q0020DA0005000500064Q000700023Q00122Q000800073Q00122Q000900086Q000700096Q00053Q00020006A90005002800013Q000476012Q002800012Q00FC000600043Q0020220006000600042Q00580004000600052Q00F8000600013Q0020DA0006000600064Q000800023Q00122Q000900093Q00122Q000A000A6Q0008000A6Q00063Q00020006A90006003400013Q000476012Q003400012Q00FC000700043Q0020220007000700042Q00580004000700062Q00F8000700013Q0020DA0007000700064Q000900023Q00122Q000A000B3Q00122Q000B000C6Q0009000B6Q00073Q00020012B30008000D3Q002658010800690001000E000476012Q006900012Q00F8000900033Q0010610009000F00044Q000900013Q00202Q0009000900104Q000B8Q000C00036Q000D00036Q0009000D000200062Q0009004A00010001000476012Q004A00012Q000A000A00014Q0085010A00023Q002029000A000900110006A90002005400013Q000476012Q00540001002064000B000A00122Q008A010D00024Q00BB000B000D00020006A9000B005400013Q000476012Q005400012Q000A000B00014Q0085010B00023Q002029000B000A0013000EBF001400610001000B000476012Q00610001002029000B000A00150006A9000B006100013Q000476012Q006100010006A90007006600013Q000476012Q00660001002064000B000A00122Q008A010D00074Q00BB000B000D00020006A9000B006600013Q000476012Q006600012Q00FC000B00043Q002022000B000B00042Q00580004000B000A002022000800080004000476012Q003C00012Q000A000B6Q0085010B00023Q000476012Q003C00012Q000A00096Q0085010900024Q0043012Q00017Q002E3Q0003153Q0046696E6446697273744368696C644F66436C612Q7303083Q00CE112C38420873E203073Q001A866441592C67030D3Q00466C2Q6F724D6174657269616C03043Q00456E756D03083Q004D6174657269616C2Q033Q0041697203043Q00C2E23D2603053Q00C491835043030E3Q0046696E6446697273744368696C642Q033Q0049734103083Q003CB1150D28E90CA403063Q00887ED066687803073Q005B86C150AA412903083Q003118EAAE23CF325D030D3Q0043752Q72656E7443616D65726103043Q0024F7FC8C03053Q00116C929DE8030A3Q007ED304E83D9C44D107E203063Q00C82BA3748D4F030A3Q0093392A86A2C0ECAD253203073Q0083DF565DE3D09403103Q00CB50BBB713BAEA4184B912A1D344A4A203063Q00D583252QD67D030C3Q000A2E23ABD4363B20ADC0342603053Q0081464B45DF030D3Q0074C2F4E168DA56DBF6FB5DFD4B03063Q008F26AB93891C03043Q006D61746803043Q006875676503063Q0069706169727303083Q00F283AAF633E2C6C403073Q00B4B0E2D993638303143Q00576F726C64546F56696577706F7274506F696E7403083Q00506F736974696F6E03073Q00566563746F72322Q033Q006E657703013Q005803013Q005903093Q004D61676E6974756465030A3Q00E6A93F02C18D2015C0B603043Q0067B3D94F03103Q0062A211D44F83AA4E8513DA55BCA258A303073Q00C32AD77CB521EC03043Q00255C363A03063Q00986D39575E45049A3Q0006243Q000400010001000476012Q000400012Q0027010400044Q0085010400023Q00206400043Q00012Q003A01065Q00122Q000700023Q00122Q000800036Q000600086Q00043Q00020006F20005001400010004000476012Q0014000100202900050004000400123F000600053Q00202900060006000600202900060006000700060E0105001300010006000476012Q001300012Q002601056Q000A000500013Q0006A90005002C00013Q000476012Q002C00010006A90002002C00013Q000476012Q002C00012Q00F800065Q0012B3000700083Q0012B3000800094Q00BB00060008000200060E0102002C00010006000476012Q002C000100206400063Q000A2Q008A010800024Q00BB0006000800020006A90006002C00013Q000476012Q002C000100206400070006000B2Q003A01095Q00122Q000A000C3Q00122Q000B000D6Q0009000B6Q00073Q00020006A90007002C00013Q000476012Q002C00012Q0085010600024Q00F800065Q0012B30007000E3Q0012B30008000F4Q00BB0006000800020006150001007D00010006000476012Q007D00010006A90003007D00013Q000476012Q007D00012Q00F8000600013Q0020290006000600100006A90006007D00013Q000476012Q007D00012Q00F8000600013Q0020680006000600104Q000700056Q00085Q00122Q000900113Q00122Q000A00126Q0008000A00024Q00095Q00122Q000A00133Q00122Q000B00146Q0009000B00022Q00F8000A5Q00120F010B00153Q00122Q000C00166Q000A000C00024Q000B5Q00122Q000C00173Q00122Q000D00186Q000B000D00024Q000C5Q00122Q000D00193Q00122Q000E001A4Q00BB000C000E00022Q0081010D5Q00122Q000E001B3Q00122Q000F001C6Q000D000F6Q00073Q00012Q0027010800083Q00120D0109001D3Q00202Q00090009001E00122Q000A001F6Q000B00076Q000A0002000C00044Q00780001002064000F3Q000A2Q008A0111000E4Q00BB000F001100020006A9000F007800013Q000476012Q007800010020640010000F000B2Q003A01125Q00122Q001300203Q00122Q001400216Q001200146Q00103Q00020006A90010007800013Q000476012Q007800010020640010000600220020290012000F00232Q006F0110001200110006A90011007800013Q000476012Q0078000100123F001200243Q0020290012001200250020290013001000260020290014001000272Q00BB0012001400022Q002Q0112001200030020290012001200280006C90012007800010009000476012Q007800012Q008A010900124Q008A0108000F3Q0006EC000A005B00010002000476012Q005B00010006A90008007D00013Q000476012Q007D00012Q0085010800023Q00206400063Q000A2Q008A010800014Q00BB0006000800020006240006009800010001000476012Q0098000100206400063Q000A2Q00AF00085Q00122Q000900293Q00122Q000A002A6Q0008000A6Q00063Q000200062Q0006009800010001000476012Q0098000100206400063Q000A2Q00AF00085Q00122Q0009002B3Q00122Q000A002C6Q0008000A6Q00063Q000200062Q0006009800010001000476012Q0098000100206400063Q000A2Q003A01085Q00122Q0009002D3Q00122Q000A002E6Q0008000A6Q00063Q00022Q0085010600024Q0043012Q00017Q00153Q0003083Q00506F736974696F6E030E3Q0046696E6446697273744368696C6403103Q00D1C207A2B0DD5DACCBD805B78ED346BC03083Q00C899B76AC3DEB23403153Q0046696E6446697273744368696C644F66436C612Q7303083Q001AF6853C47553BE703063Q003A5283E85D29028Q00030D3Q00466C2Q6F724D6174657269616C03043Q00456E756D03083Q004D6174657269616C2Q033Q0041697203073Q00566563746F72332Q033Q006E657703013Q005803043Q006D61746803053Q00636C616D7003013Q0059025Q008046C0025Q00804B4003013Q005A093B3Q0020290009000200010006240003000400010001000476012Q000400012Q0085010900023Q002064000A000100022Q00AF000C5Q00122Q000D00033Q00122Q000E00046Q000C000E6Q000A3Q000200062Q000A000D00010001000476012Q000D00012Q008A010A00024Q00F8000B00014Q006E000C8Q000D000A6Q000E00076Q000B000E00024Q000C00026Q000D00046Q000E00056Q000F00066Q000C000F00020020DA000D000100054Q000F5Q00122Q001000063Q00122Q001100076Q000F00116Q000D3Q00020012B3000E00083Q0006A9000D002900013Q000476012Q00290001002029000F000D000900123F0010000A3Q00202900100010000B00202900100010000C000615000F002900010010000476012Q002900010006B0000E002900010008000476012Q002900010012B3000E00083Q00123F000F000D3Q002029000F000F000E0020290010000B000F2Q002F01100010000C00123F001100103Q0020290011001100110020290012000B00120012B3001300133Q0012B3001400144Q00BB0011001400022Q002F01110011000C2Q007B01110011000E0020330012000B00154Q00120012000C4Q000F001200024Q000F0009000F4Q000F00028Q00017Q002D3Q0003093Q0043686172616374657203063Q00506172656E74030E3Q00497344657363656E64616E744F6603153Q0046696E6446697273744368696C644F66436C612Q7303083Q00AB42DD1453308A5303063Q005FE337B0753D030E3Q0046696E6446697273744368696C6403103Q00306B2E4AA517772779A4176A134AB90C03053Q00CB781E432B03063Q004865616C7468028Q00030D3Q0043752Q72656E7443616D65726103083Q00506F736974696F6E03063Q00434672616D6503093Q004D61676E697475646503103Q004765744D6F7573654C6F636174696F6E03023Q005F47030F3Q004D6F62696C6553686966744C6F636B030D3Q004D6F626C6541696D696E67496E030D3Q004D6F7573654265686176696F7203043Q00456E756D030A3Q004C6F636B43656E746572030C3Q0056696577706F727453697A6503073Q00566563746F72322Q033Q006E657703013Q0058026Q00E03F03013Q005903143Q00576F726C64546F56696577706F7274506F696E7403013Q005A026Q66FA3F2Q033Q00E1295F03053Q00B991452D8F03043Q00891718B403053Q00BCEA7F79C603043Q002A3D1C9703043Q00E35852732Q033Q004B0AB703063Q0013237FDAC76203043Q000CFA18F603043Q00827C9B6A030A3Q00C6C8E4AAA6F858B6C6DF03083Q00DFB5AB96CFC3961C03063Q004833F0BA5A4803053Q00692C5A83CE0BD13Q0006A93Q000500013Q000476012Q000500012Q00F8000B5Q0006153Q00070001000B000476012Q000700012Q0027010B000B4Q0085010B00023Q002029000B3Q00010006A9000B001200013Q000476012Q00120001002029000C000B00020006A9000C001200013Q000476012Q00120001002064000C000B00032Q00F8000E00014Q00BB000C000E0002000624000C001400010001000476012Q001400012Q0027010C000C4Q0085010C00023Q002064000C000B00042Q003A010E00023Q00122Q000F00053Q00122Q001000066Q000E00106Q000C3Q00020020DA000D000B00074Q000F00023Q00122Q001000083Q00122Q001100096Q000F00116Q000D3Q00020006A9000C002700013Q000476012Q002700010006A9000D002700013Q000476012Q00270001002029000E000C000A000E0B010B00290001000E000476012Q002900012Q0027010E000E4Q0085010E00023Q0006A90004003200013Q000476012Q003200012Q00F8000E00034Q008A010F000B4Q004C000E000200020006A9000E003200013Q000476012Q003200012Q0027010E000E4Q0085010E00023Q0006A90005003B00013Q000476012Q003B00012Q00F8000E00044Q008A010F000B4Q004C000E000200020006A9000E003B00013Q000476012Q003B00012Q0027010E000E4Q0085010E00023Q0006A90007004400013Q000476012Q004400012Q00F8000E00054Q008A010F000B4Q004C000E000200020006A9000E004400013Q000476012Q004400012Q0027010E000E4Q0085010E00023Q0006A90006004D00013Q000476012Q004D00012Q00F8000E00064Q008A010F6Q004C000E000200020006A9000E004D00013Q000476012Q004D00012Q0027010E000E4Q0085010E00024Q00F8000E00013Q002029000E000E000C000624000E005300010001000476012Q005300012Q0027010F000F4Q0085010F00023Q002029000F000D000D0020040110000E000E00202Q00100010000D4Q000F000F001000202Q000F000F000F00062Q0002005C0001000F000476012Q005C00012Q0027011000104Q0085011000024Q00F8001000073Q0020D20010001000104Q00100002000200122Q001100113Q00202Q00110011001200062Q0011006E00010001000476012Q006E000100123F001100113Q0020290011001100130006240011006E00010001000476012Q006E00012Q00F8001100073Q00204500110011001400122Q001200153Q00202Q00120012001400202Q00120012001600062Q0011007700010012000476012Q007700010020290011000E0017001272011200183Q00202Q00120012001900202Q00130011001A00202Q00130013001B00202Q00140011001C00202Q00140014001B4Q0012001400024Q001000124Q00F8001100084Q00390112000B6Q001300086Q001400096Q001500106Q00110015000200062Q0011008100010001000476012Q008100012Q0027011200124Q0085011200023Q0020640012000E001D00202900140011000D2Q006F0112001400130006A90013008900013Q000476012Q0089000100202900140012001E0026EA0014008B0001000B000476012Q008B00012Q0027011400144Q0085011400023Q00123F001400183Q00202B01140014001900202Q00150012001A00202Q00160012001C4Q0014001600024Q00140014001000202Q00140014000F00064Q00980001000A000476012Q009800010006C90001009800010014000476012Q009800012Q0027011500154Q0085011500023Q0006153Q009F0001000A000476012Q009F000100202C01150001001F0006C90015009F00010014000476012Q009F00012Q0027011500154Q0085011500023Q0006A9000300AB00013Q000476012Q00AB00012Q00F8001500093Q0020A00016000E000E00202Q00160016000D00202Q00170011000D4Q0018000B6Q00150018000200062Q001500AB00010001000476012Q00AB00012Q0027011500154Q0085011500024Q009D00153Q00072Q004B011600023Q00122Q001700203Q00122Q001800216Q0016001800024Q001500166Q001600023Q00122Q001700223Q00122Q001800236Q0016001800024Q00150016000B2Q004B011600023Q00122Q001700243Q00122Q001800256Q0016001800024Q00150016000D4Q001600023Q00122Q001700263Q00122Q001800276Q0016001800024Q00150016000C2Q004B011600023Q00122Q001700283Q00122Q001800296Q0016001800024Q0015001600114Q001600023Q00122Q0017002A3Q00122Q0018002B6Q0016001800024Q0015001600142Q00F8001600023Q0012B30017002C3Q0012B30018002D4Q00BB0016001800022Q005800150016000F2Q0085011500024Q0043012Q00017Q00053Q0003043Q006D61746803043Q006875676503063Q00697061697273030A3Q00476574506C6179657273030A3Q007363722Q656E446973740A333Q0006A90009001200013Q000476012Q001200012Q00F8000A6Q0030000B00096Q000C8Q000D00016Q000E00026Q000F00036Q001000046Q001100056Q001200066Q001300076Q001400086Q001500096Q000A0015000200062Q000A001200013Q000476012Q001200012Q0085010A00024Q0027010A000A3Q001250010B00013Q00202Q000B000B000200122Q000C00036Q000D00013Q00202Q000D000D00044Q000D000E6Q000C3Q000E00044Q002F00012Q00F800116Q00E3001200106Q00138Q001400016Q001500026Q001600036Q001700046Q001800056Q001900066Q001A00076Q001B00086Q001C001C6Q0011001C000200062Q0011002F00013Q000476012Q002F00010020290012001100050006C90012002F0001000B000476012Q002F0001002029000B001100052Q008A010A00113Q0006EC000C001B00010002000476012Q001B00012Q0085010A00024Q0043012Q00017Q00173Q00030D3Q0053696C656E74456E61626C6564030F3Q0053696C656E744869744368616E6365026Q00594003043Q006D61746803063Q0072616E646F6D026Q00F03F03093Q0053696C656E74464F56030A3Q0041696D4D617844697374030F3Q0053696C656E7457612Q6C436865636B030E3Q0053696C656E7449676E6F72654B4F03103Q0053696C656E7449676E6F726543726577030E3Q0053696C656E7449676E6F72652Q46030A3Q0053696C656E7450617274030A3Q0041696D416972506172742Q033Q00706C7203043Q006368617203043Q0070617274030D3Q0053696C656E7450726564696374030F3Q004175746F50696E6750726564696374030D3Q004175746F50696E675363616C65030F3Q004D616E75616C507265646963744D73030C3Q005265736F6C7665724D6F6465030D3Q004A756D704F2Q6673657450637401494Q00F800015Q0006A90001000700013Q000476012Q000700012Q00F8000100013Q0020290001000100010006240001000900010001000476012Q000900012Q00272Q0100014Q00852Q0100023Q0006A93Q001A00013Q000476012Q001A00012Q00F8000100013Q0020290001000100020026582Q01001A00010003000476012Q001A000100123F000100043Q0020E200010001000500122Q000200063Q00122Q000300036Q0001000300024Q000200013Q00202Q00020002000200062Q0002001A00010001000476012Q001A00012Q00272Q0100014Q00852Q0100024Q00F8000100024Q0056010200013Q00202Q0002000200074Q000300013Q00202Q0003000300084Q000400013Q00202Q0004000400094Q000500013Q00202Q00050005000A4Q000600016Q000700013Q00202900070007000B2Q00F8000800013Q00202900080008000C2Q00F8000900013Q00202900090009000D2Q00F8000A00013Q002029000A000A000E2Q0027010B000B4Q00BB0001000B00020006240001003200010001000476012Q003200012Q0027010200024Q0085010200024Q00F8000200033Q0020D100030001000F00202Q00040001001000202Q0005000100114Q000600013Q00202Q0006000600124Q000700013Q00202Q0007000700134Q000800013Q00202Q0008000800144Q000900013Q0020290009000900152Q00F8000A00013Q002029000A000A00162Q00F8000B00013Q002029000B000B001700200F000B000B00032Q00BB0002000B00022Q008A010300023Q0020290004000100112Q008A010500014Q009A000300024Q0043012Q00017Q00083Q0003023Q006F7303053Q00636C6F636B027B14AE47E17AA43F030F3Q0053696C656E744869744368616E6365026Q00594003043Q006D61746803063Q0072616E646F6D026Q00F03F00223Q0012EB3Q00013Q00206Q00026Q000100024Q00018Q00013Q0001000E2Q0003001800010001000476012Q001800012Q007B8Q00F8000100023Q002029000100010004000EBF0005001600010001000476012Q0016000100123F000100063Q0020CE00010001000700122Q000200083Q00122Q000300056Q0001000300024Q000200023Q00202Q00020002000400062Q0001000200010002000476012Q001600012Q00262Q016Q000A000100014Q007B000100014Q00F8000100013Q0006240001001D00010001000476012Q001D00012Q00272Q0100014Q00852Q0100024Q00F8000100034Q000A00026Q00952Q0100024Q008900016Q0043012Q00017Q001E3Q0003043Q0074797065030C3Q00682Q6F6B66756E6374696F6E03083Q00F9F5BCBA1C37F0EE03063Q005E9F80D2D96803063Q0067657441696D03083Q0056EC08BC4B76F67403083Q001A309966DF3F1F9903103Q0067657463612Q6C6261636B76616C756503083Q001E56EDC9125F441603073Q002B782383AA663603053Q007063612Q6C030E3Q00682Q6F6B6D6574616D6574686F6403083Q00F926070926F1F03D03063Q00989F53696A5203113Q006765746E616D6563612Q6C6D6574686F6403083Q0087D35FF1DD558EC803063Q003CE1A63192A9030B3Q00636865636B63612Q6C657203083Q00290B2129150E201003063Q00674F7E4F4A6103043Q0067616D65030A3Q001131F5F7230BF8F7220203043Q00964E6E9B030B3Q006E65772Q636C6F7375726503083Q0083D029E2B017B04E03083Q0020E5A54781C47EDF03073Q0043E5D12Q5336CA03073Q00B21CBAB83D375303083Q00C2D8493FE607FACA03073Q0095A4AD275C926E00974Q00F87Q0006A93Q000400013Q000476012Q000400012Q0043012Q00014Q000A3Q00014Q00D57Q00124Q00013Q00122Q000100028Q000200024Q000100013Q00122Q000200033Q00122Q000300046Q00010003000200064Q002700010001000476012Q002700012Q00F83Q00023Q0006A93Q002700013Q000476012Q0027000100123F3Q00014Q00C7000100023Q00202Q0001000100056Q000200024Q000100013Q00122Q000200063Q00122Q000300076Q00010003000200064Q002700010001000476012Q0027000100123F3Q00024Q00F8000100023Q00202900010001000500068401023Q000100052Q00F83Q00044Q00F83Q00054Q00F83Q00014Q00F83Q00064Q00F83Q00034Q00BB3Q000200022Q007B3Q00034Q00F83Q00073Q0006A93Q003C00013Q000476012Q003C000100123F3Q00013Q0012732Q0100088Q000200024Q000100013Q00122Q000200093Q00122Q0003000A6Q00010003000200064Q003C00010001000476012Q003C000100123F3Q000B3Q0006842Q010001000100062Q00F83Q00074Q00F83Q00014Q00F83Q00084Q00F83Q00044Q00F83Q00054Q00F83Q00064Q0077012Q0002000100123F3Q00013Q0012732Q01000C8Q000200024Q000100013Q00122Q0002000D3Q00122Q0003000E6Q00010003000200064Q009600010001000476012Q0096000100123F3Q00013Q0012732Q01000F8Q000200024Q000100013Q00122Q000200103Q00122Q000300116Q00010003000200064Q009600010001000476012Q0096000100123F3Q00013Q0012732Q0100128Q000200024Q000100013Q00122Q000200133Q00122Q000300146Q00010003000200064Q009600010001000476012Q00960001000684012Q0002000100062Q00F83Q00044Q00F83Q00094Q00F83Q00014Q00F83Q00054Q00F83Q000A4Q00F83Q000B3Q00123B2Q01000C3Q00122Q000200156Q000300013Q00122Q000400163Q00122Q000500176Q00030005000200122Q000400013Q00122Q000500186Q0004000200024Q000500013Q00122Q000600193Q00122Q0007001A6Q00050007000200062Q0004007200010005000476012Q0072000100123F000400184Q008A01056Q004C0004000200020006240004007300010001000476012Q007300012Q008A01046Q00BB0001000400022Q007B0001000B4Q00F80001000C3Q0006A90001009600013Q000476012Q009600010006842Q010003000100062Q00F83Q00044Q00F83Q00054Q00F83Q000C4Q00F83Q00014Q00F83Q000A4Q00F83Q000D3Q00123B0102000C3Q00122Q000300156Q000400013Q00122Q0005001B3Q00122Q0006001C6Q00040006000200122Q000500013Q00122Q000600186Q0005000200024Q000600013Q00122Q0007001D3Q00122Q0008001E6Q00060008000200062Q0005009300010006000476012Q0093000100123F000500184Q008A010600014Q004C0005000200020006240005009400010001000476012Q009400012Q008A010500014Q00BB0002000500022Q007B0002000D4Q0043012Q00013Q00043Q00073Q00030D3Q0053696C656E74456E61626C656403063Q00747970656F6603073Q003445EEE70D52BE03043Q009362208D03093Q004D61676E697475646502FCA9F1D24D62503F03043Q00556E697402224Q00F800025Q0006A90002001C00013Q000476012Q001C00012Q00F8000200013Q0020290002000200010006A90002001C00013Q000476012Q001C000100123F000200024Q009D01038Q0002000200024Q000300023Q00122Q000400033Q00122Q000500046Q00030005000200062Q0002001C00010003000476012Q001C00012Q00F8000200034Q000A000300014Q004C0002000200020006A90002001C00013Q000476012Q001C00012Q002Q010300023Q002029000400030005000E430006001C00010004000476012Q001C00010020290004000300070020290005000300052Q00FA000400034Q00F8000200044Q002C00038Q000400016Q000200046Q00029Q0000017Q00093Q0003103Q0067657463612Q6C6261636B76616C7565030E3Q007B08A4BAACB58A402F89A0AABB8103073Q00E43466E7D6C5D003043Q007479706503083Q0018F57BC9FE8216D803083Q00B67E8015AA8AEB79030C3Q00682Q6F6B66756E6374696F6E03083Q008DCF3BE5921A3F0803083Q0066EBBA5586E6735000243Q001271012Q00016Q00018Q000200013Q00122Q000300023Q00122Q000400036Q000200049Q00000200122Q000100046Q00028Q0001000200024Q000200013Q00122Q000300053Q00122Q000400066Q00020004000200062Q0001002300010002000476012Q0023000100123F000100043Q001273010200076Q0001000200024Q000200013Q00122Q000300083Q00122Q000400096Q00020004000200062Q0001002300010002000476012Q0023000100123F000100074Q008A01025Q00068401033Q000100052Q00F83Q00034Q00F83Q00044Q00F83Q00014Q00F83Q00054Q00F83Q00024Q00BB0001000300022Q007B000100024Q0043012Q00013Q00013Q00093Q00030D3Q0053696C656E74456E61626C65642Q033Q0076053303073Q0042376C5E3F12B403063Q00747970656F6603073Q0022888623284B4703063Q003974EDE5574703043Q00556E697403083Q00879ED8D452DE689903073Q0027CAD18D87178E01324Q00F800025Q0006A90002002C00013Q000476012Q002C00012Q00F8000200013Q0020290002000200010006A90002002C00013Q000476012Q002C00012Q00F8000200023Q0012B3000300023Q0012B3000400034Q00BB0002000400020006153Q002000010002000476012Q002000012Q00A4010200034Q00F8000300034Q000A000400014Q004C0003000200020006A90003002C00013Q000476012Q002C000100123F000400044Q009D010500026Q0004000200024Q000500023Q00122Q000600053Q00122Q000700066Q00050007000200062Q0004002C00010005000476012Q002C00012Q002Q0104000300020020290004000400072Q0085010400023Q000476012Q002C00012Q00F8000200023Q0012B3000300083Q0012B3000400094Q00BB0002000400020006153Q002C00010002000476012Q002C00012Q00F8000200034Q000A000300014Q004C0002000200020006A90002002C00013Q000476012Q002C00012Q0085010200024Q00F8000200044Q003B00038Q00048Q00028Q00029Q0000017Q001B3Q00030B3Q00636865636B63612Q6C657203113Q006765746E616D6563612Q6C6D6574686F64030A3Q009C76C1766D1FA869D66103063Q007ADA1FB3133E030A3Q00B52QDFC4FAA457A5D3DF03073Q0025D3B6ADA1A9C1026Q00F03F030D3Q00426C6F636B436865636B65727303043Q007479706503063Q00E42E5FD0267C03073Q00D9975A2DB9481B03063Q00737472696E672Q033Q00737562026Q00204003083Q00E054C2317DE64ED803053Q0036A31C8772030D3Q0053696C656E74456E61626C656403103Q001DCB59835A7A05D448914B4F27C874D003063Q001F48BB3DE22E030E3Q00F61647D3537B09CC1350D777713703073Q0044A36623B2271E027Q004003063Q00756E7061636B03143Q009D71D6C416B98205BB43D2C80CA1A01DB775D4D303083Q0071DE10BAA763D5E3026Q000840026Q00104001733Q00123F000200014Q00950002000100020006240002006D00010001000476012Q006D00012Q00F800025Q0006A90002006D00013Q000476012Q006D000100123F000200024Q00950002000100022Q00F8000300013Q0006153Q006D00010003000476012Q006D00012Q00F8000300023Q0012B3000400033Q0012B3000500044Q00BB00030005000200060E0102001800010003000476012Q001800012Q00F8000300023Q0012B3000400053Q0012B3000500064Q00BB0003000500020006150002006D00010003000476012Q006D00012Q009D00036Q00FD00046Q008600033Q00010020290004000300072Q00F8000500033Q0020290005000500080006A90005003700013Q000476012Q0037000100123F000500094Q009D010600046Q0005000200024Q000600023Q00122Q0007000A3Q00122Q0008000B6Q00060008000200062Q0005003700010006000476012Q0037000100123F0005000C3Q00206A00050005000D4Q000600043Q00122Q000700073Q00122Q0008000E6Q0005000800024Q000600023Q00122Q0007000F3Q00122Q000800106Q00060008000200062Q0005003700010006000476012Q003700012Q0027010500054Q0085010500024Q00F8000500033Q0020290005000500110006A90005005400013Q000476012Q005400012Q00F8000500023Q0012B3000600123Q0012B3000700134Q00BB00050007000200060E0104004700010005000476012Q004700012Q00F8000500023Q0012B3000600143Q0012B3000700154Q00BB0005000700020006150004005400010005000476012Q005400012Q00F8000500044Q00950005000100020006A90005006D00013Q000476012Q006D00010010B10103001600052Q0020000600056Q00075Q00122Q000800176Q000900036Q000800096Q00068Q00065Q00044Q006D00012Q00F8000500033Q0020290005000500110006A90005006D00013Q000476012Q006D00012Q00F8000500023Q0012B3000600183Q0012B3000700194Q00BB0005000700020006150004006D00010005000476012Q006D00012Q00F8000500044Q00960005000100060006A90005006D00013Q000476012Q006D00010006A90006006D00013Q000476012Q006D00010010B10103001A00060010380003001B00054Q000700056Q00085Q00122Q000900176Q000A00036Q0009000A6Q00078Q00076Q00F8000200054Q003B00038Q00048Q00028Q00029Q0000017Q00093Q00030B3Q00636865636B63612Q6C6572030D3Q0053696C656E74456E61626C656403083Q00726177657175616C2Q033Q00EB80D003063Q00B5A3E9A42QE103063Q00434672616D652Q033Q006E657703063Q00648A2C70559F03043Q001730EB5E02323Q00123F000200014Q00950002000100020006240002002C00010001000476012Q002C00012Q00F800025Q0006A90002002C00013Q000476012Q002C00012Q00F8000200013Q0020290002000200020006A90002002C00013Q000476012Q002C000100123F000200034Q008A01036Q00F8000400024Q00BB0002000400020006A90002002C00013Q000476012Q002C00012Q00F8000200033Q0012B3000300043Q0012B3000400054Q00BB0002000400020006150001002100010002000476012Q002100012Q00F8000200044Q00950002000100020006A90002002C00013Q000476012Q002C000100123F000300063Q00208F0103000300074Q000400026Q000300046Q00035Q00044Q002C00012Q00F8000200033Q0012B3000300083Q0012B3000400094Q00BB0002000400020006150001002C00010002000476012Q002C00012Q00F8000200044Q00960002000100030006A90003002C00013Q000476012Q002C00012Q0085010300024Q00F8000200054Q002C00038Q000400016Q000200046Q00029Q0000017Q00113Q0003043Q0074797065030C3Q00682Q6F6B66756E6374696F6E03083Q00F5321E1C0E12FC2903063Q007B9347707F7A03063Q0067657441696D03053Q007063612Q6C03103Q0067657463612Q6C6261636B76616C756503083Q00CAD88C7252C5C28C03053Q0026ACADE211030E3Q00682Q6F6B6D6574616D6574686F6403083Q00BEAD123FACB1133203043Q005C2QD87C03043Q0067616D65030A3Q00640DA241F05E31AD4CF103053Q009D3B52CC2003073Q000701EAF4EDEFCB03083Q00D1585E839A898AB3005E4Q00F87Q0006243Q000400010001000476012Q000400012Q0043012Q00014Q000A8Q00D57Q00124Q00013Q00122Q000100028Q000200024Q000100013Q00122Q000200033Q00122Q000300046Q00010003000200064Q003800010001000476012Q003800012Q00F83Q00023Q0006A93Q001F00013Q000476012Q001F00012Q00F83Q00033Q0006A93Q001F00013Q000476012Q001F00012Q00F83Q00033Q0020295Q00050006A93Q001F00013Q000476012Q001F000100123F3Q00063Q001272000100026Q000200033Q00202Q0002000200054Q000300028Q000300012Q0027017Q007B3Q00024Q00F83Q00043Q0006A93Q003600013Q000476012Q003600012Q00F83Q00053Q0006A93Q003600013Q000476012Q0036000100123F3Q00013Q0012732Q0100078Q000200024Q000100013Q00122Q000200083Q00122Q000300096Q00010003000200064Q003600010001000476012Q0036000100123F3Q00063Q0006842Q013Q000100032Q00F83Q00054Q00F83Q00014Q00F83Q00044Q0077012Q000200012Q0027017Q007B3Q00043Q00123F3Q00013Q0012732Q01000A8Q000200024Q000100013Q00122Q0002000B3Q00122Q0003000C6Q00010003000200064Q005D00010001000476012Q005D00012Q00F83Q00063Q0006A93Q004D00013Q000476012Q004D000100123F3Q00063Q00124F2Q01000A3Q00122Q0002000D6Q000300013Q00122Q0004000E3Q00122Q0005000F6Q0003000500024Q000400068Q000400012Q00F83Q00073Q0006A93Q005900013Q000476012Q0059000100123F3Q00063Q00124F2Q01000A3Q00122Q0002000D6Q000300013Q00122Q000400103Q00122Q000500116Q0003000500024Q000400078Q000400012Q0027017Q007B3Q00064Q0027017Q007B3Q00074Q0043012Q00013Q00013Q00043Q0003103Q0067657463612Q6C6261636B76616C7565030E3Q00621F0FE3441422FB641F3AE0461403043Q008F2D714C030C3Q00682Q6F6B66756E6374696F6E000E3Q0012EF3Q00016Q00018Q000200013Q00122Q000300023Q00122Q000400036Q000200049Q00000200064Q000D00013Q000476012Q000D000100123F000100044Q008A01026Q00F8000300024Q00922Q01000300012Q0043012Q00017Q00043Q0003053Q00706169727303063Q0052656D6F766503053Q007063612Q6C0001184Q00F800016Q0057000100013Q0006240001000500010001000476012Q000500012Q0043012Q00013Q00123F000200014Q008A010300014Q002A000200020004000476012Q001300010006A90006001200013Q000476012Q001200010020290007000600020006A90007001200013Q000476012Q0012000100123F000700033Q00068401083Q000100012Q008A012Q00064Q00770107000200012Q003D01055Q0006EC0002000900010002000476012Q000900012Q00F800025Q00205401023Q00042Q0043012Q00013Q00013Q00013Q0003063Q0052656D6F766500044Q00F87Q0020645Q00012Q0077012Q000200012Q0043012Q00017Q00033Q0003053Q00706169727303073Q0056697369626C650100010A3Q00123F000100014Q008A01026Q002A000100020003000476012Q000700010006A90005000700013Q000476012Q000700010030520105000200030006EC0001000400010002000476012Q000400012Q0043012Q00017Q00783Q002Q033Q00CE31A703043Q0090AC5EDF03063Q00171EB746360A03043Q0027446FC203063Q00D4A9FFE86CA303063Q00D7B6C687A71903063Q00BE58FF499F4C03043Q0028ED298A03043Q00CF64D8FF03053Q002AA7149A9803063Q0079EFB743632403063Q00412A9EC2221103053Q001237700D3F03083Q008E7A47326C4D8D7B03063Q0026B3EA19291003053Q005B75C29F7803053Q001B0F333A3203073Q00447A7D5E78559103063Q00240DDA5FDADC03073Q00DA777CAF3EA8B903063Q00A4E245E6A4E203043Q00A4C5902803063Q00B0E1BF8ACFB303063Q00D6E390CAEBBD03043Q00E3A48A7E03083Q005C8DC5E71B70D33303043Q00D2FA92B703053Q00B1869FEAC303043Q00B4E539AF03053Q00A9DD8B5FC003043Q00EA8E672B03063Q0046BEEB1F5F4203063Q00A9F61BF2F0A903053Q0085DA827A8603043Q0008FAFBD003073Q00585C9F83A4BCC303063Q00943CBE48D2F903073Q00BDE04EDF2BB78B03043Q0002F5841303053Q00A14E9CEA7603043Q00A483E58D03043Q00BCC7D7A903043Q00D000517E03053Q00889C693F1B03043Q0018B8556603043Q00547BEC1903043Q00DC82A41203063Q00D590EBCA77CC03043Q00202CEC7B03073Q002D4378BE4A484303043Q000C2BE3A003083Q008940428DC599E88E03044Q00E410F403053Q00E863B042C603043Q00C028262Q03083Q004C8C4148661BED9903043Q0049F83A8303073Q00DE2ABA76B2B76103043Q0071E54A8F03043Q00EA3D8C2403043Q0022FF962003053Q006F41BDDA1203043Q006F42153003073Q00CF232B7B556B3C03043Q00738892BB03053Q001910CAC08A03043Q00D1C2A3E703063Q00949DABCD82C903043Q0020F6467B03063Q009643B41449B103043Q00A111144803043Q002DED787A03063Q00626F784F757403093Q00546869636B6E652Q73026Q00084003053Q00436F6C6F7203063Q00436F6C6F72332Q033Q006E6577028Q0003063Q0046692Q6C656401002Q033Q00626F78026Q33F33F03043Q00687042672Q0103053Q00687042617203053Q0061726D426703063Q0061726D42617203073Q0066726F6D524742025Q00805140025Q00E06540025Q00E06F4003063Q0069706169727303043Q006E616D6503043Q00696E666F03063Q0073746174757303063Q0043656E74657203073Q004F75746C696E6503043Q0053697A65026Q002A4003043Q00466F6E74027Q004003063Q0074726163657203043Q00D4DC8E7D03043Q004CB788C203043Q0079D2C96A03073Q00741A868558302F03043Q001DF592B503063Q00127EA1C084DD03043Q005C1C9C5603053Q00363F48CE6403043Q00CB7B692B03063Q001BA839251A8503043Q002E8850FA03053Q00B74DCA1CC803043Q001411BB5903043Q00687753E903043Q00F6DA157003053Q002395984742029A5Q99F93F0154013Q00F800016Q0057000100013Q0006A90001000500013Q000476012Q000500012Q00852Q0100024Q009D00023Q00112Q005E000300013Q00122Q000400013Q00122Q000500026Q0003000500024Q000400026Q000500013Q00122Q000600033Q00122Q000700046Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400053Q00122Q000500066Q0003000500024Q000400026Q000500013Q00122Q000600073Q00122Q000700086Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400093Q00122Q0005000A6Q0003000500024Q000400026Q000500013Q00122Q0006000B3Q00122Q0007000C6Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q0004000D3Q00122Q0005000E6Q0003000500024Q000400026Q000500013Q00122Q0006000F3Q00122Q000700106Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400113Q00122Q000500126Q0003000500024Q000400026Q000500013Q00122Q000600133Q00122Q000700146Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400153Q00122Q000500166Q0003000500024Q000400026Q000500013Q00122Q000600173Q00122Q000700186Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400193Q00122Q0005001A6Q0003000500024Q000400026Q000500013Q00122Q0006001B3Q00122Q0007001C6Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q0004001D3Q00122Q0005001E4Q00BB0003000500022Q00F8000400024Q003A010500013Q00122Q0006001F3Q00122Q000700206Q000500076Q00043Q00022Q00580002000300042Q005E000300013Q00122Q000400213Q00122Q000500226Q0003000500024Q000400026Q000500013Q00122Q000600233Q00122Q000700246Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400253Q00122Q000500266Q0003000500024Q000400026Q000500013Q00122Q000600273Q00122Q000700286Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400293Q00122Q0005002A6Q0003000500024Q000400026Q000500013Q00122Q0006002B3Q00122Q0007002C6Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q0004002D3Q00122Q0005002E6Q0003000500024Q000400026Q000500013Q00122Q0006002F3Q00122Q000700306Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400313Q00122Q000500326Q0003000500024Q000400026Q000500013Q00122Q000600333Q00122Q000700346Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400353Q00122Q000500366Q0003000500024Q000400026Q000500013Q00122Q000600373Q00122Q000700386Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q000400393Q00122Q0005003A6Q0003000500024Q000400026Q000500013Q00122Q0006003B3Q00122Q0007003C6Q000500076Q00043Q00024Q0002000300044Q000300013Q00122Q0004003D3Q00122Q0005003E4Q00BB0003000500022Q00F8000400024Q003A010500013Q00122Q0006003F3Q00122Q000700406Q000500076Q00043Q00022Q00780102000300044Q000300013Q00122Q000400413Q00122Q000500426Q0003000500024Q000400024Q003A010500013Q00122Q000600433Q00122Q000700446Q000500076Q00043Q00022Q00780102000300044Q000300013Q00122Q000400453Q00122Q000500466Q0003000500024Q000400024Q003A010500013Q00122Q000600473Q00122Q000700486Q000500076Q00043Q00022Q00580002000300042Q008A2Q0100023Q0020290002000100490006A9000200DC00013Q000476012Q00DC00010020290002000100490030610102004A004B00202Q00020001004900122Q0003004D3Q00202Q00030003004E00122Q0004004F3Q00122Q0005004F3Q00122Q0006004F6Q00030006000200102Q0002004C00030020290002000100490030520102005000510020290002000100520006A9000200E300013Q000476012Q00E300010020290002000100520030520102004A00530020290002000100520030520102005000510020290002000100540006A9000200F000013Q000476012Q00F0000100202900020001005400306101020050005500202Q00020001005400122Q0003004D3Q00202Q00030003004E00122Q0004004F3Q00122Q0005004F3Q00122Q0006004F6Q00030006000200102Q0002004C00030020290002000100560006A9000200F500013Q000476012Q00F500010020290002000100560030520102005000550020290002000100570006A9000200022Q013Q000476012Q00022Q0100202900020001005700306101020050005500202Q00020001005700122Q0003004D3Q00202Q00030003004E00122Q0004004F3Q00122Q0005004F3Q00122Q0006004F6Q00030006000200102Q0002004C00030020290002000100580006A90002000F2Q013Q000476012Q000F2Q0100202900020001005800306101020050005500202Q00020001005800122Q0003004D3Q00202Q00030003005900122Q0004005A3Q00122Q0005005B3Q00122Q0006005C6Q00030006000200102Q0002004C000300123F0002005D4Q00C8000300033Q00202Q00040001005E00202Q00050001005F00202Q0006000100604Q0003000300012Q002A000200020004000476012Q001D2Q010006A90006001D2Q013Q000476012Q001D2Q010030520106006100550030520106006200550030520106006300640030520106006500660006EC000200172Q010002000476012Q00172Q010020290002000100670006A9000200242Q013Q000476012Q00242Q010020290002000100670030520102004A005300123F0002005D4Q0019000300076Q000400013Q00122Q000500683Q00122Q000600696Q0004000600024Q000500013Q00122Q0006006A3Q00122Q0007006B6Q0005000700024Q000600013Q00122Q0007006C3Q00122Q0008006D6Q0006000800024Q000700013Q00122Q0008006E3Q00122Q0009006F6Q0007000900024Q000800013Q00122Q000900703Q00122Q000A00716Q0008000A00024Q000900013Q00122Q000A00723Q00122Q000B00736Q0009000B00024Q000A00013Q00122Q000B00743Q00122Q000C00756Q000A000C00024Q000B00013Q00122Q000C00763Q00122Q000D00776Q000B000D6Q00033Q00012Q002A000200020004000476012Q004E2Q012Q00570007000100060006A90007004E2Q013Q000476012Q004E2Q012Q00570007000100060030520107004A00780006EC000200492Q010002000476012Q00492Q012Q00F800026Q005800023Q00012Q00852Q0100024Q0043012Q00017Q00023Q0003053Q007063612Q6C00010B4Q00F800016Q0057000100013Q0006A90001000A00013Q000476012Q000A000100123F000200013Q00068401033Q000100012Q008A012Q00014Q00770102000200012Q00F800025Q00205401023Q00022Q0043012Q00013Q00013Q00013Q0003073Q0044657374726F7900044Q00F87Q0020645Q00012Q0077012Q000200012Q0043012Q00017Q00403Q0003093Q00436861726163746572030C3Q004368616D73456E61626C656403063Q00506172656E74030E3Q00497344657363656E64616E744F6603153Q0046696E6446697273744368696C644F66436C612Q7303083Q0031FD4FB13416E14603053Q005A798822D003063Q004865616C7468028Q0003083Q00496E7374616E63652Q033Q006E657703093Q00EF075216CB075216D303043Q007EA76E3503043Q004E616D6503063Q001E182FF5CF0003063Q005F5D704E98BC03073Q0041646F726E2Q6503123Q004368616D7346692Q6C436F6C6F724E616D6503073Q004372696D736F6E03153Q004368616D734F75746C696E65436F6C6F724E616D6503053Q005768697465030E3Q004368616D73436F6C6F724D6F6465030C3Q00E4FB8018FDFE9D81D69710F303073Q00B2A195E57584DE03023Q004B4F03043Q004372657703063Q00A0DEDCA0B51E03083Q0043E8BBBDCCC176C603043Q006D61746803053Q00636C616D702Q033Q006D617803093Q004D61784865616C7468026Q00F03F03063Q00436F6C6F723303073Q0066726F6D52474203053Q00666C2Q6F72025Q00E06F40026Q00444003073Q00B92FBC2E390DF803073Q008FEB4ED5405B6203073Q0066726F6D48535603023Q006F7303053Q00636C6F636B026Q00D03F026Q33EB3F03143Q004368616D73486967686C6967687454617267657403043Q00476F6C6403093Q0046692Q6C436F6C6F72030C3Q004F75746C696E65436F6C6F7203103Q0046692Q6C5472616E73706172656E637903113Q004368616D7346692Q6C5472616E73506374026Q00594003133Q004F75746C696E655472616E73706172656E637903143Q004368616D734F75746C696E655472616E7350637403093Q0044657074684D6F6465030A3Q004368616D73446570746803083Q00A24B87E565B2884C03063Q00D6ED28E4891003043Q00456E756D03123Q00486967686C6967687444657074684D6F646503083Q004F2Q636C75646564030B3Q00416C776179734F6E546F7003073Q00456E61626C65642Q0102C73Q00202900023Q00012Q00F800035Q0020290003000300020006A90003000F00013Q000476012Q000F00010006A90002000F00013Q000476012Q000F00010020290003000200030006A90003000F00013Q000476012Q000F00010020640003000200042Q00F8000500014Q00BB0003000500020006240003001500010001000476012Q001500010006A90002001400013Q000476012Q001400012Q00F8000300024Q008A010400024Q00770103000200012Q0043012Q00013Q0020640003000200052Q003A010500033Q00122Q000600063Q00122Q000700076Q000500076Q00033Q00020006A90003002000013Q000476012Q002000010020290004000300080026EA0004002400010009000476012Q002400012Q00F8000400024Q008A010500024Q00770104000200012Q0043012Q00014Q00F8000400044Q00570004000400020006A90004002B00013Q000476012Q002B00010020290005000400030006240005003E00010001000476012Q003E000100123F0005000A3Q00202900050005000B2Q003A010600033Q00122Q0007000C3Q00122Q0008000D6Q000600086Q00053Q00022Q0055000400056Q000500033Q00122Q0006000F3Q00122Q000700106Q00050007000200202Q00063Q000E4Q00050005000600102Q0004000E00054Q000500053Q00102Q0004000300052Q00F8000500044Q005800050002000400202900050004001100060E0105004200010002000476012Q004200010010B10104001100022Q00F8000500064Q00F800065Q0020290006000600122Q00570005000500060006240005004A00010001000476012Q004A00012Q00F8000500063Q0020290005000500132Q00F8000600064Q00F800075Q0020290007000700142Q00570006000600070006240006005200010001000476012Q005200012Q00F8000600063Q0020290006000600152Q00F800075Q00200B0007000700164Q000800033Q00122Q000900173Q00122Q000A00186Q0008000A000200062Q0007006A00010008000476012Q006A00012Q00F8000700074Q008A010800024Q004C0007000200020006A90007006200013Q000476012Q006200012Q00F8000700063Q002029000500070019000476012Q00A000012Q00F8000700084Q008A01086Q004C0007000200020006A9000700A000013Q000476012Q00A000012Q00F8000700063Q00202900050007001A000476012Q00A000012Q00F800075Q00200B0007000700164Q000800033Q00122Q0009001B3Q00122Q000A001C6Q0008000A000200062Q0007008D00010008000476012Q008D000100123F0007001D3Q00206600070007001E00202Q00080003000800122Q0009001D3Q00202Q00090009001F00202Q000A0003002000122Q000B00216Q0009000B00024Q00080008000900122Q000900093Q00122Q000A00214Q00BB0007000A0002001280000800223Q00202Q00080008002300122Q0009001D3Q00202Q00090009002400102Q000A0021000700202Q000A000A00254Q00090002000200122Q000A001D3Q00202Q000A000A002400202Q000B000700252Q004C000A000200020012B3000B00264Q00BB0008000B00022Q008A010500083Q000476012Q00A000012Q00F800075Q00200B0007000700164Q000800033Q00122Q000900273Q00122Q000A00286Q0008000A000200062Q000700A000010008000476012Q00A0000100123F000700223Q0020D800070007002900122Q0008002A3Q00202Q00080008002B4Q00080001000200202Q00080008002C00202Q00080008002100122Q0009002D3Q00122Q000A00216Q0007000A00024Q000500074Q00F800075Q00202900070007002E0006A9000700AA00013Q000476012Q00AA00010006A9000100AA00013Q000476012Q00AA00012Q00F8000700063Q00202900050007002F2Q00F8000700063Q0020290006000700150010B101040030000500109B0004003100064Q00075Q00202Q00070007003300202Q00070007003400102Q0004003200074Q00075Q00202Q00070007003600202Q00070007003400102Q0004003500074Q00075Q00200B0007000700384Q000800033Q00122Q000900393Q00122Q000A003A6Q0008000A000200062Q000700C100010008000476012Q00C1000100123F0007003B3Q00202900070007003C00202900070007003D000624000700C400010001000476012Q00C4000100123F0007003B3Q00202900070007003C00202900070007003E0010B10104003700070030520104003F00402Q0043012Q00017Q00053Q0003053Q00706169727303063Q00506172656E7403053Q007063612Q6C03053Q007461626C6503053Q00636C65617200163Q00123F3Q00014Q00F800016Q002A3Q00020002000476012Q000F00010006A90003000E00013Q000476012Q000E00010020290005000300020006A90005000E00013Q000476012Q000E000100123F000500033Q00068401063Q000100022Q008A012Q00034Q008A012Q00044Q00770105000200012Q003D01035Q0006EC3Q000400010002000476012Q0004000100123F3Q00043Q0020295Q00052Q00F800016Q0077012Q000200012Q0043012Q00013Q00013Q00013Q00030A3Q0043616E436F2Q6C69646500044Q00F88Q00F8000100013Q0010B1012Q000100012Q0043012Q00017Q00193Q0003093Q004D61676E697475646502FCA9F1D24D62503F030D3Q0052617963617374506172616D732Q033Q006E6577030A3Q0046696C7465725479706503043Q00456E756D03113Q005261796361737446696C7465725479706503073Q004578636C756465030E3Q0046696E6446697273744368696C6403073Q00ACE4E1D611A38103063Q00C6E5838FB963026Q00F03F031A3Q0046696C74657244657363656E64616E7473496E7374616E63657303113Q005265737065637443616E436F2Q6C6964652Q0103073Q005261796361737403083Q00506F736974696F6E03043Q00556E697402CD5QCCFC3F03043Q006D6174682Q033Q006D6178028Q0003083Q0044697374616E6365029A5Q99A93F03063Q00434672616D6503393Q0020290003000200010026580103000400010002000476012Q000400012Q0043012Q00013Q00123F000300033Q0020C00003000300044Q00030001000200122Q000400063Q00202Q00040004000700202Q00040004000800102Q0003000500044Q000400016Q00058Q0004000100012Q00F800055Q0020DA0005000500094Q000700013Q00122Q0008000A3Q00122Q0009000B6Q000700096Q00053Q00020006A90005001A00013Q000476012Q001A00012Q00FC000600043Q00202200060006000C2Q00580004000600050010B10103000D00040030B40003000E000F4Q00065Q00202Q00060006001000202Q00080001001100202Q00090002001200202Q000A0002000100202Q000A000A00134Q00090009000A4Q000A00036Q0006000A000200062Q0006003500013Q000476012Q0035000100123F000700143Q00209400070007001500122Q000800163Q00202Q00090006001700202Q0009000900134Q000700090002000E2Q0018003800010007000476012Q0038000100202900080001001900206E0109000200124Q0009000900074Q00080008000900102Q00010019000800044Q003800010020290007000100192Q007B0107000700020010B12Q01001900072Q0043012Q00017Q00483Q0003093Q0043686172616374657203153Q0046696E6446697273744368696C644F66436C612Q7303083Q007999A5725F83A17703043Q001331ECC8030E3Q0046696E6446697273744368696C6403103Q00D622FBB6EAB5F733C4B8EBAECE36E4A303063Q00DA9E5796D78403063Q004865616C7468028Q00030A3Q00466C79456E61626C656403063Q00466C794B657903063Q00DA12CEE32F3103073Q00AD9B7EB9825642030D3Q0043752Q72656E7443616D65726103073Q00566563746F723303043Q007A65726F03093Q0049734B6579446F776E03043Q00456E756D03073Q004B6579436F646503013Q005703063Q00434672616D65030A3Q004C2Q6F6B566563746F7203013Q005303013Q0044030B3Q005269676874566563746F7203013Q004103053Q00537061636503053Q00794178697303093Q004C6566745368696674030B3Q004C656674436F6E74726F6C03163Q00412Q73656D626C794C696E65617256656C6F636974792Q033Q006E6577027B14AE47E17A843F03173Q00412Q73656D626C79416E67756C617256656C6F6369747903093Q004D61676E697475646503043Q00556E697403083Q00466C7953702Q656403063Q004E6F636C6970030C3Q0054617267657453747261666503043Q00722Q6F7403063Q00506172656E74030B3Q0053747261666553702Q656403043Q006D6174682Q033Q00636F73030A3Q00537472616665446973742Q033Q0073696E03083Q00506F736974696F6E03013Q005803013Q005903013Q005A03063Q006C2Q6F6B4174030C3Q004D6163726F456E61626C656403083Q004D6163726F4B657903063Q00C4AAADC691FF03063Q008C85C6DAA7E803023Q005F4703093Q004D6163726F5469636B03043Q007469636B03053Q006174616E3203063Q00416E676C6573030D3Q004D6F7665446972656374696F6E029A5Q99A93F2Q033Q006D6178030A3Q004D6163726F53702Q656403093Q0057616C6B53702Q6564030C3Q0053702Q6564456E61626C656403043Q0042686F70030D3Q00466C2Q6F724D6174657269616C03083Q004D6174657269616C2Q033Q0041697203043Q004A756D703Q014F013Q00F800015Q0006A90001000500013Q000476012Q000500012Q00F800015Q0020290001000100010006240001000800010001000476012Q000800012Q0043012Q00013Q0020640002000100022Q003A010400013Q00122Q000500033Q00122Q000600046Q000400066Q00023Q00020020DA0003000100054Q000500013Q00122Q000600063Q00122Q000700076Q000500076Q00033Q00020006A90002001B00013Q000476012Q001B00010006A90003001B00013Q000476012Q001B00010020290004000200080026EA0004001C00010009000476012Q001C00012Q0043012Q00014Q00F8000400023Q00202900040004000A0006A90004002C00013Q000476012Q002C00012Q00F8000400023Q00203900040004000B4Q000500013Q00122Q0006000C3Q00122Q0007000D6Q00050007000200062Q0004002B00010005000476012Q002B00012Q00F8000400033Q000476012Q002C00012Q002601046Q000A000400013Q0006A90004009E00013Q000476012Q009E00012Q00F8000500043Q00202900050005000E00123F0006000F3Q0020290006000600100006A90005007E00013Q000476012Q007E00012Q00F8000700053Q00200800070007001100122Q000900123Q00202Q00090009001300202Q0009000900144Q00070009000200062Q0007003F00013Q000476012Q003F00010020290007000500150020290007000700162Q007B0106000600072Q00F8000700053Q00200800070007001100122Q000900123Q00202Q00090009001300202Q0009000900174Q00070009000200062Q0007004A00013Q000476012Q004A00010020290007000500150020290007000700162Q002Q0106000600072Q00F8000700053Q00200800070007001100122Q000900123Q00202Q00090009001300202Q0009000900184Q00070009000200062Q0007005500013Q000476012Q005500010020290007000500150020290007000700192Q007B0106000600072Q00F8000700053Q00200800070007001100122Q000900123Q00202Q00090009001300202Q00090009001A4Q00070009000200062Q0007006000013Q000476012Q006000010020290007000500150020290007000700192Q002Q0106000600072Q00F8000700053Q00200800070007001100122Q000900123Q00202Q00090009001300202Q00090009001B4Q00070009000200062Q0007006B00013Q000476012Q006B000100123F0007000F3Q00202900070007001C2Q007B0106000600072Q00F8000700053Q00201200070007001100122Q000900123Q00202Q00090009001300202Q00090009001D4Q00070009000200062Q0007007B00010001000476012Q007B00012Q00F8000700053Q00200800070007001100122Q000900123Q00202Q00090009001300202Q00090009001E4Q00070009000200062Q0007007E00013Q000476012Q007E000100123F0007000F3Q00202900070007001C2Q002Q01060006000700123F0007000F3Q00207401070007002000122Q000800093Q00122Q000900213Q00122Q000A00096Q0007000A000200102Q0003001F000700122Q0007000F3Q00202Q00070007001000102Q00030022000700202Q000700060023000E2Q0021009D00010007000476012Q009D00010020290007000600242Q0036000800023Q00202Q0008000800254Q0007000700084Q000700076Q000800023Q00202Q00080008002600062Q0008009800013Q000476012Q009800010020290008000300152Q007B0108000800070010B1010300150008000476012Q009D00012Q00F8000800064Q008A010900014Q008A010A00034Q008A010B00074Q00920108000B00012Q0043012Q00014Q00F8000500023Q0020290005000500270006A9000500DB00013Q000476012Q00DB00012Q00F8000500073Q0006A9000500DB00013Q000476012Q00DB00012Q00F8000500073Q0020290005000500280006A9000500DB00013Q000476012Q00DB00012Q00F8000500073Q0020290005000500280020290006000500290006A9000600DB00013Q000476012Q00DB00012Q00F8000600084Q00F6000700023Q00202Q00070007002A4Q000700076Q0006000600074Q000600083Q00122Q0006002B3Q00202Q00060006002C4Q000700086Q0006000200024Q000700023Q00202Q00070007002D4Q00060006000700122Q0007002B3Q00202Q00070007002E4Q000800086Q0007000200024Q000800023Q00202Q00080008002D4Q00070007000800122Q0008000F3Q00202Q00080008002000202Q00090005002F00202Q0009000900304Q00090009000600202Q000A0005002F00202Q000A000A003100202Q000B0005002F00202Q000B000B00324Q000B000B00074Q0008000B000200122Q000900153Q00202Q0009000900334Q000A00083Q00122Q000B000F3Q00202Q000B000B002000202Q000C0005002F00202Q000C000C003000202Q000D0008003100202Q000E0005002F00202Q000E000E00324Q000B000E6Q00093Q000200102Q0003001500096Q00014Q00F8000500023Q0020290005000500340006A9000500EB00013Q000476012Q00EB00012Q00F8000500023Q0020390005000500354Q000600013Q00122Q000700363Q00122Q000800376Q00060008000200062Q000500EA00010006000476012Q00EA00012Q00F8000500093Q000476012Q00EB00012Q002601056Q000A000500013Q0006A90005001E2Q013Q000476012Q001E2Q0100123F000600383Q0012B00107003A6Q00070001000200102Q0006003900074Q000600043Q00202Q00060006000E00062Q0006000A2Q013Q000476012Q000A2Q010020290007000600150020B201070007001600122Q0008002B3Q00202Q00080008003B00202Q0009000700304Q000900093Q00202Q000A000700324Q000A000A6Q0008000A000200122Q000900153Q00202Q00090009002000202Q000A0003002F4Q00090002000200122Q000A00153Q00202Q000A000A003C00122Q000B00096Q000C00083Q00122Q000D00096Q000A000D00024Q00090009000A00102Q00030015000900202900070002003D002029000700070023000E43003E001D2Q010007000476012Q001D2Q0100123F0007002B3Q00201B00070007003F00122Q000800096Q000900023Q00202Q00090009004000202Q000A000200414Q00090009000A4Q0007000900024Q000800064Q004C010900016Q000A00033Q00202Q000B0002003D4Q000B000B00074Q000B000B6Q0008000B00012Q0043012Q00014Q00F8000600023Q0020290006000600420006A9000600372Q013Q000476012Q00372Q0100202900060002003D002029000600060023000E43003E00372Q010006000476012Q00372Q0100123F0006002B3Q00200C01060006003F00122Q000700096Q000800023Q00202Q00080008004100202Q0009000200414Q0008000800094Q000600080002000E2Q000900372Q010006000476012Q00372Q012Q00F8000700064Q004C010800016Q000900033Q00202Q000A0002003D4Q000A000A00064Q000A000A6Q0007000A00012Q00F8000600023Q0020290006000600430006A90006004E2Q013Q000476012Q004E2Q0100202900060002004400123F000700123Q00202900070007004500202900070007004600060E0106004E2Q010007000476012Q004E2Q0100202900060002003D002029000600060023000E43003E004E2Q010006000476012Q004E2Q012Q00F8000600053Q00200800060006001100122Q000800123Q00202Q00080008001300202Q00080008001B4Q00060008000200062Q0006004E2Q013Q000476012Q004E2Q010030520102004700482Q0043012Q00017Q00013Q00030A3Q0041696D456E61626C656401074Q00F800015Q0010B12Q0100013Q0006243Q000600010001000476012Q000600012Q00272Q0100014Q007B000100014Q0043012Q00017Q00013Q0003073Q0041696D4D6F646502034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q0003063Q0041696D4B657902034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q0003073Q0041696D5061727402034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q00030A3Q0041696D4169725061727402034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q0003093Q0041696D537469636B7901034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030A3Q0053686F7741696D464F5601034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003063Q0041696D464F5601034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030F3Q0041696D464F56436F6C6F724E616D6502034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q0003093Q0041696D536D2Q6F746801034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030A3Q0041696D4D61784469737401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030C3Q0041696D57612Q6C436865636B01034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030B3Q0041696D49676E6F72654B4F01034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030D3Q0041696D49676E6F72654372657701034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030B3Q0041696D49676E6F72652Q4601034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030C3Q0054617267657453747261666501034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030A3Q005374726166654469737401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030B3Q0053747261666553702Q656401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030A3Q0041696D5072656469637401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030F3Q004175746F50696E675072656469637401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030D3Q004175746F50696E675363616C6501034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030F3Q004D616E75616C507265646963744D7301034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030C3Q005265736F6C7665724D6F646502034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q00030D3Q004A756D704F2Q6673657450637401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030D3Q0053696C656E74456E61626C656401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030D3Q0053686F7753696C656E74464F5601034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003093Q0053696C656E74464F5601034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003123Q0053696C656E74464F56436F6C6F724E616D6502034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q00030A3Q0053696C656E745061727402034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q00030F3Q0053696C656E744869744368616E636501034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030D3Q0053696C656E745072656469637401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030F3Q0053696C656E7457612Q6C436865636B01034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030E3Q0053696C656E7449676E6F72654B4F01034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003103Q0053696C656E7449676E6F72654372657701034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030E3Q005472692Q676572456E61626C656401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030A3Q005472692Q6765724B657902034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q00030E3Q005472692Q67657244656C61794D7301034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030F3Q005472692Q676572486561644F6E6C7901034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030C3Q004368616D73456E61626C656401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030A3Q004368616D73446570746802034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q00030E3Q004368616D73436F6C6F724D6F646502034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q0003123Q004368616D7346692Q6C436F6C6F724E616D6502034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q0003153Q004368616D734F75746C696E65436F6C6F724E616D6502034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q0003113Q004368616D7346692Q6C5472616E7350637401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003143Q004368616D734F75746C696E655472616E7350637401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003143Q004368616D73486967686C6967687454617267657401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030A3Q00457370456E61626C656401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003063Q00457370426F7801034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003093Q00457370436F726E657201034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003073Q004573704E616D6501034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030C3Q004573704865616C746842617201034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030B3Q0045737041726D6F7242617201034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003093Q00457370576561706F6E01034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030B3Q0045737044697374616E636501034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003093Q0045737053746174757301034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030A3Q004573705472616365727301034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030A3Q004573704D61784469737401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030E3Q0045737053686F774B6E6F636B656401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030D3Q00416C7761797353686F77464F5601034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003093Q00464F5646692Q6C656401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030D3Q00464F564F70616369747950637401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030C3Q0053686F77536E61706C696E6501034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030B3Q0053686F7750726564446F7401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003093Q00416E7469426C696E6401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030A3Q0046752Q6C62726967687401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003053Q004E6F466F6701034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030C3Q00437573746F6D43616D464F5601034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003093Q0043616D657261464F5601034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030C3Q0053702Q6564456E61626C656401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003093Q0057616C6B53702Q656401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030C3Q004D6163726F456E61626C656401054Q00252Q015Q00102Q000100016Q00018Q000100018Q00017Q00013Q0003083Q004D6163726F4B657902034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q00030A3Q004D6163726F53702Q656401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030C3Q00416E7469536C6F77646F776E01034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003073Q00496E664A756D7001034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003043Q0042686F7001034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030A3Q00466C79456E61626C656401044Q00F800015Q0010B12Q0100014Q007B3Q00014Q0043012Q00017Q00013Q0003063Q00466C794B657902034Q00F800025Q0010B10102000100012Q0043012Q00017Q00013Q0003083Q00466C7953702Q656401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003063Q004E6F636C697001074Q00F800015Q0010B12Q0100013Q0006243Q000600010001000476012Q000600012Q00F8000100014Q001F0001000100012Q0043012Q00017Q00013Q00030A3Q004175746F52656C6F616401034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003093Q004175746F53746F6D7001034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003093Q00416E746953746F6D7001034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003083Q00436173684175726101034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030D3Q00436173684175726152616E676501034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q00030D3Q00426C6F636B436865636B65727301034Q00F800015Q0010B12Q0100014Q0043012Q00017Q00013Q0003073Q00416E746941666B01034Q00F800015Q0010B12Q0100014Q0043012Q00019Q002Q0001024Q007B8Q0043012Q00017Q00093Q0003093Q00436861726163746572030E3Q0046696E6446697273744368696C6403103Q0074108EC838D34258378CC622EC4A4E1103073Q002B3C65E3A956BC03163Q00412Q73656D626C794C696E65617256656C6F6369747903073Q00566563746F723303043Q007A65726F03063Q00434672616D6503023Q004346001A4Q00069Q00000100019Q0000014Q000100023Q00062Q0001000800013Q000476012Q000800012Q00F8000100023Q0020290001000100010006F20002001000010001000476012Q001000010020640002000100022Q003A010400033Q00122Q000500033Q00122Q000600046Q000400066Q00023Q00020006A93Q001900013Q000476012Q001900010006A90002001900013Q000476012Q0019000100123F000300063Q0020290003000300070010B101020005000300202900033Q00090010B10102000800032Q0043012Q00019Q002Q0001024Q007B8Q0043012Q00017Q00303Q00030E3Q0046696E6446697273744368696C6403073Q00830F46E099AF0C03053Q00EBCA68288F03043Q003E8314A903043Q00D96DEB7B03093Q0043686172616374657203103Q000F9C73577EDFC4B91586714240D1DFA903083Q00DD47E91E3610B0AD03043Q006D61746803043Q006875676503063Q00697061697273030B3Q004765744368696C6472656E03063Q00737472696E672Q033Q0073756203043Q004E616D65026Q00F03F03043Q001CF95FBB03043Q00DF549C3E03153Q0046696E6446697273744368696C644F66436C612Q73030D3Q00F5F0EBDEBC1FD3E8E7DEA334C403063Q005BB69C82BDD72Q033Q0049734103083Q005C72BF504E72BE4103043Q00351E13CC03083Q00506F736974696F6E03093Q004D61676E697475646503043Q00D1E5718003053Q00C7998010E4030D3Q00F226EC1AACF52FF11CA4C525F703053Q00C7B14A857903043Q007479706503113Q0066697265636C69636B6465746563746F7203083Q00BEDCB2FD23CF25B603073Q004AD8A9DC9E57A603063Q00434672616D6503163Q00412Q73656D626C794C696E65617256656C6F6369747903073Q00566563746F723303043Q007A65726F2Q033Q006E6577028Q00026Q000840027Q004003043Q007461736B03043Q007761697402EC51B81E85EBC13F03053Q007063612Q6C027B14AE47E17AC43F03063Q00506172656E7400964Q00099Q00000100019Q0000014Q000100023Q00202Q0001000100014Q000300033Q00122Q000400023Q00122Q000500036Q000300056Q00013Q000200062Q0002001200010001000476012Q001200010020640002000100012Q003A010400033Q00122Q000500043Q00122Q000600056Q000400066Q00023Q00022Q00F8000300043Q0006A90003001700013Q000476012Q001700012Q00F8000300043Q0020290003000300060006F20004001F00010003000476012Q001F00010020640004000300012Q003A010600033Q00122Q000700073Q00122Q000800086Q000600086Q00043Q00020006A93Q002500013Q000476012Q002500010006A90002002500013Q000476012Q002500010006240004002600010001000476012Q002600012Q0043012Q00014Q0027010500053Q00125C000600093Q00202Q00060006000A00122Q0007000B3Q00202Q00080002000C4Q000800096Q00073Q000900044Q0056000100123F000C000D3Q0020C3000C000C000E00202Q000D000B000F00122Q000E00106Q000F8Q000C000F000200062Q000C005600013Q000476012Q00560001002064000C000B00012Q003A010E00033Q00122Q000F00113Q00122Q001000126Q000E00106Q000C3Q00020020DA000D000B00134Q000F00033Q00122Q001000143Q00122Q001100156Q000F00116Q000D3Q00020006A9000C005600013Q000476012Q00560001002064000E000C00162Q003A011000033Q00122Q001100173Q00122Q001200186Q001000126Q000E3Q00020006A9000E005600013Q000476012Q005600010006A9000D005600013Q000476012Q00560001002029000E000C0019002029000F000400192Q002Q010E000E000F002029000E000E001A0006C9000E005600010006000476012Q005600012Q008A0106000E4Q008A0105000B3Q0006EC0007002E00010002000476012Q002E00010006A90005009500013Q000476012Q009500010020640007000500012Q003A010900033Q00122Q000A001B3Q00122Q000B001C6Q0009000B6Q00073Q00020020DA0008000500134Q000A00033Q00122Q000B001D3Q00122Q000C001E6Q000A000C6Q00083Q00020006A90007009500013Q000476012Q009500010006A90008009500013Q000476012Q0095000100123F0009001F3Q001273010A00206Q0009000200024Q000A00033Q00122Q000B00213Q00122Q000C00226Q000A000C000200062Q000900950001000A000476012Q0095000100202900090004002300121D000A00253Q00202Q000A000A002600102Q00040024000A00202Q000A0007002300122Q000B00233Q00202Q000B000B002700122Q000C00283Q00122Q000D00293Q00122Q000E002A6Q000B000E00024Q000A000A000B00102Q00040023000A00122Q000A002B3Q00202Q000A000A002C00122Q000B002D6Q000A0002000100122Q000A002E3Q00122Q000B00206Q000C00086Q000A000C000100122Q000A002B3Q00202Q000A000A002C00122Q000B002F6Q000A0002000100062Q0004009500013Q000476012Q00950001002029000A000400300006A9000A009500013Q000476012Q0095000100123F000A00253Q002029000A000A00260010B101040024000A0010B10104002300092Q0043012Q00017Q00053Q0003043Q007479706503093Q00777269746566696C6503083Q0023A1EE5231BDEF5F03043Q003145D48003053Q007063612Q6C00113Q001264012Q00013Q00122Q000100028Q000200024Q00015Q00122Q000200033Q00122Q000300046Q00010003000200064Q000A00010001000476012Q000A00012Q0043012Q00013Q00123F3Q00053Q0006842Q013Q000100032Q00F83Q00014Q00F83Q00024Q00F83Q00034Q0077012Q000200012Q0043012Q00013Q00013Q00033Q0003093Q00777269746566696C6503083Q004346475F46494C45030A3Q004A534F4E456E636F646500093Q0012FE3Q00016Q00015Q00202Q0001000100024Q000200013Q00202Q0002000200034Q000400026Q000200049Q0000016Q00017Q00093Q0003043Q007479706503063Q00697366696C6503083Q001119DEF1F51E03DE03053Q0081776CB09203083Q007265616466696C6503083Q003ADA09CE3107133203073Q007C5CAF67AD456E03083Q004346475F46494C4503053Q007063612Q6C00223Q001297012Q00013Q00122Q000100028Q000200024Q00015Q00122Q000200033Q00122Q000300046Q00010003000200064Q001200010001000476012Q0012000100123F3Q00013Q00123F000100054Q004C3Q000200022Q00F800015Q0012B3000200063Q0012B3000300074Q00BB00010003000200060E012Q001300010001000476012Q001300012Q0043012Q00013Q00123F3Q00024Q00F8000100013Q0020290001000100082Q004C3Q000200020006243Q001A00010001000476012Q001A00012Q0043012Q00013Q00123F3Q00093Q0006842Q013Q000100042Q00F83Q00014Q00F83Q00024Q00F88Q00F83Q00034Q0077012Q000200012Q0043012Q00013Q00013Q00083Q0003083Q007265616466696C6503083Q004346475F46494C45030A3Q004A534F4E4465636F646503043Q007479706503053Q00D539013BC403043Q0057A1586303053Q0070616972732Q00273Q0012DC3Q00016Q00015Q00202Q0001000100026Q000200024Q000100013Q00202Q0001000100034Q00038Q00010003000200122Q000200044Q009D010300016Q0002000200024Q000300023Q00122Q000400053Q00122Q000500066Q00030005000200062Q0002002600010003000476012Q0026000100123F000200074Q008A010300014Q002A000200020004000476012Q002400012Q00F8000700034Q00570007000700050026A90107002400010008000476012Q0024000100123F000700044Q0087000800066Q00070002000200122Q000800046Q000900036Q0009000900054Q00080002000200062Q0007002400010008000476012Q002400012Q00F8000700034Q00580007000500060006EC0002001500010002000476012Q001500012Q0043012Q00017Q00243Q00030D3Q0055736572496E7075745479706503043Q00456E756D03083Q004B6579626F61726403073Q004B6579436F646503053Q00537061636503073Q00496E664A756D7003093Q0043686172616374657203153Q0046696E6446697273744368696C644F66436C612Q7303083Q002112ABAE2523BEB703083Q00D36967C6CF4B4CD7030E3Q0046696E6446697273744368696C6403103Q00E6B2BDEE7003B3B2FCA8BFFB4E0DA8A203083Q00D6AEC7D08F1E6CDA030D3Q00466C2Q6F724D6174657269616C03083Q004D6174657269616C2Q033Q0041697203023Q006F7303053Q00636C6F636B02EC51B81E85EBC13F03163Q00412Q73656D626C794C696E65617256656C6F6369747903073Q00566563746F72332Q033Q006E657703013Q005803043Q006D6174682Q033Q006D617803093Q004A756D70506F776572026Q00494003013Q005A030A3Q00466C79456E61626C656403063Q00466C794B657903063Q0030881CABBC4503083Q002971E46BCAC536B8030C3Q004D6163726F456E61626C656403083Q004D6163726F4B657903063Q005B812F5D639E03043Q003C1AED58027B4Q00F800025Q0006A90002000500013Q000476012Q000500010006A90001000600013Q000476012Q000600012Q0043012Q00013Q00202900023Q000100123F000300023Q0020290003000300010020290003000300030006150002007A00010003000476012Q007A000100202900023Q000400123F000300023Q0020290003000300040020290003000300050006150002004C00010003000476012Q004C00012Q00F8000200013Q0020290002000200060006A90002004C00013Q000476012Q004C00012Q00F8000200023Q0006A90002001B00013Q000476012Q001B00012Q00F8000200023Q0020290002000200070006F20003002300010002000476012Q002300010020640003000200082Q003A010500033Q00122Q000600093Q00122Q0007000A6Q000500076Q00033Q00020006F20004002B00010002000476012Q002B000100206400040002000B2Q003A010600033Q00122Q0007000C3Q00122Q0008000D6Q000600086Q00043Q00020006A90003004C00013Q000476012Q004C00010006A90004004C00013Q000476012Q004C000100202900050003000E00123F000600023Q00202900060006000F0020290006000600100006150005004C00010006000476012Q004C000100123F000500113Q0020510005000500124Q0005000100024Q000600046Q000500050006000E2Q0013004C00010005000476012Q004C000100123F000500113Q0020290005000500122Q00950005000100022Q007B000500043Q00202900050004001400123F000600153Q00202900060006001600202900070005001700123F000800183Q00202900080008001900202900090003001A0012B3000A001B4Q00BB0008000A000200202900090005001C2Q00BB0006000900020010B10104001400062Q00F8000200013Q00202900020002001D0006A90002006300013Q000476012Q006300012Q00F8000200013Q00203900020002001E4Q000300033Q00122Q0004001F3Q00122Q000500206Q00030005000200062Q0002006300010003000476012Q0063000100202900023Q000400123D000300023Q00202Q0003000300044Q000400013Q00202Q00040004001E4Q00030003000400062Q0002006300010003000476012Q006300012Q00F8000200054Q0088000200024Q007B000200054Q00F8000200013Q0020290002000200210006A90002007A00013Q000476012Q007A00012Q00F8000200013Q0020390002000200224Q000300033Q00122Q000400233Q00122Q000500246Q00030005000200062Q0002007A00010003000476012Q007A000100202900023Q000400123D000300023Q00202Q0003000300044Q000400013Q00202Q0004000400224Q00030003000400062Q0002007A00010003000476012Q007A00012Q00F8000200064Q0088000200024Q007B000200064Q0043012Q00017Q00023Q0003073Q00416E746941666B03053Q007063612Q6C000F4Q00F87Q0006A93Q000E00013Q000476012Q000E00012Q00F83Q00013Q0020295Q00010006A93Q000E00013Q000476012Q000E00012Q00F83Q00023Q0006A93Q000E00013Q000476012Q000E000100123F3Q00023Q0006842Q013Q000100012Q00F83Q00024Q0077012Q000200012Q0043012Q00013Q00013Q00043Q0003113Q0043617074757265436F6E74726F2Q6C6572030C3Q00436C69636B42752Q746F6E3203073Q00566563746F72322Q033Q006E6577000A4Q006F7Q00206Q00016Q000200019Q0000206Q000200122Q000200033Q00202Q0002000200044Q000200019Q0000016Q00017Q00024Q0003093Q0043686172616374657201114Q00F800015Q0020542Q013Q00012Q00F8000100014Q008A01026Q00772Q010002000100202900013Q00020006A90001000B00013Q000476012Q000B00012Q00F8000100023Q00202900023Q00022Q00772Q01000200012Q00F8000100033Q0006150001001000013Q000476012Q001000012Q00272Q0100014Q007B000100034Q0043012Q00017Q000B3Q0003063Q004E6F636C697003093Q0043686172616374657203063Q00697061697273030E3Q0047657444657363656E64616E74732Q033Q0049734103083Q00FA2B67E39ED9386003053Q00CEB84A1486030A3Q0043616E436F2Q6C696465003Q012Q002A4Q00F87Q0006A93Q000700013Q000476012Q000700012Q00F83Q00013Q0020295Q00010006243Q000800010001000476012Q000800012Q0043012Q00014Q00F83Q00023Q0006A93Q000D00013Q000476012Q000D00012Q00F83Q00023Q0020295Q00020006243Q001000010001000476012Q001000012Q0043012Q00013Q00123F000100033Q00206400023Q00042Q00AA000200034Q004200013Q0003000476012Q002700010020640006000500052Q003A010800033Q00122Q000900063Q00122Q000A00076Q0008000A6Q00063Q00020006A90006002700013Q000476012Q002700010020290006000500080006A90006002700013Q000476012Q002700012Q00F8000600044Q005700060006000500260E0006002600010009000476012Q002600012Q00F8000600043Q00205401060005000A00305201050008000B0006EC0001001500010002000476012Q001500012Q0043012Q00017Q00DE3Q00030D3Q0043752Q72656E7443616D657261030C3Q00437573746F6D43616D464F56030B3Q004669656C644F665669657703093Q0043616D657261464F5603093Q0043686172616374657203153Q0046696E6446697273744368696C644F66436C612Q7303083Q00AF9FC10C38FAB78303073Q00DEE7EAAC6D5695030C3Q00416E7469536C6F77646F776E03093Q0057616C6B53702Q6564028Q00026Q003040030E3Q0046696E6446697273744368696C64030B3Q00CFE0C401C8E9C61DEEFBD303043Q00788D8FA003053Q0062A0B9514B03043Q003220CCD6030A3Q0041696D456E61626C656403063Q0041696D4B657903093Q0041696D537469636B7903063Q0041696D464F56030A3Q0041696D4D617844697374030C3Q0041696D57612Q6C436865636B030B3Q0041696D49676E6F72654B4F03103Q0041696D49676E6F72654772612Q626564030D3Q0041696D49676E6F726543726577030B3Q0041696D49676E6F72652Q4603073Q0041696D50617274030A3Q0041696D416972506172742Q033Q00706C72030C3Q0054617267657453747261666503043Q006368617203043Q0070617274030A3Q0041696D50726564696374030F3Q004175746F50696E6750726564696374030D3Q004175746F50696E675363616C65030F3Q004D616E75616C507265646963744D73030C3Q005265736F6C7665724D6F6465030D3Q004A756D704F2Q66736574506374026Q00594003073Q0041696D4D6F6465030B3Q00A546387CA110C66B3A7AB803063Q0071E6275519D303063Q00434672616D6503063Q006C2Q6F6B417403083Q00506F736974696F6E03093Q0041696D536D2Q6F7468026Q00F03F03043Q006D61746803053Q00636C616D702Q033Q0065787002FCA9F1D24D62903F026Q004540027B14AE47E17A943F03043Q004C65727003093Q00F3B413FB228B8A42D303083Q002BBEDB668847ABCB03043Q0074797065030C3Q006D6F7573656D6F766572656C03083Q00246B3E5A36773F5703043Q0039421E5003143Q00576F726C64546F56696577706F7274506F696E7403103Q004765744D6F7573654C6F636174696F6E03013Q005803013Q00592Q033Q006D617802CD5QCCE43F030D3Q0053696C656E74456E61626C656403023Q005F47030F3Q004D6F62696C6553686966744C6F636B030D3Q004D6F626C6541696D696E67496E030D3Q004D6F7573654265686176696F7203043Q00456E756D030A3Q004C6F636B43656E746572030C3Q0056696577706F727453697A6503073Q00566563746F72322Q033Q006E6577026Q00E03F030F3Q0041696D464F56436F6C6F724E616D6503073Q004372696D736F6E03123Q0053696C656E74464F56436F6C6F724E616D6503043Q00476F6C6403093Q00464F5646692Q6C6564030D3Q00464F564F706163697479506374029A5Q99A93F029A5Q99B93F03073Q0056697369626C65030A3Q0053686F7741696D464F56030D3Q00416C7761797353686F77464F5603063Q0052616469757303053Q00436F6C6F7203063Q0046692Q6C6564030C3Q005472616E73706172656E6379030D3Q0053686F7753696C656E74464F5603093Q0053696C656E74464F56030C3Q0053686F77536E61706C696E6503043Q0046726F6D03023Q00546F3Q0100030B3Q0053686F7750726564446F7403103Q0001CDAD148A36FD801BD7AF01B438E69003083Q00E449B8C075E4599403063Q00697061697273030A3Q00476574506C6179657273030A3Q00457370456E61626C656403083Q00E79C7815C1867C1003043Q0074AFE91503103Q00D6EDB347D53E36FACAB149CF013E2QEC03073Q005F9E98DE26BB5103043Q00D0B834B603063Q00A898DD55D2C303063Q004865616C7468030E3Q0045737053686F774B6E6F636B6564030D3Q0045737049676E6F72654372657703093Q004D61676E697475646503043Q0068756765030A3Q004573704D61784469737403073Q00566563746F7233026Q66F63F02CD5QCC084003013Q005A2Q033Q00616273026Q002C40028FC2F5285C8FE23F03023Q004B4F03043Q004372657703063Q00457370426F7803093Q00457370436F726E65722Q033Q00626F7803043Q0053697A6503063Q00626F784F757402EC51B81E85EBD13F026Q00144003043Q0063544C3103043Q0063544C3203043Q006354523103043Q006354523203043Q0063424C3103043Q0063424C3203043Q006342523103043Q006342523203043Q00A8EAD9D603043Q00E7CBBE9503043Q00CE09CFA303073Q007BAD5D8391DC9503043Q0015F0DF7003063Q009976A48D411403043Q00ED06B4B003063Q00608E52E6829703043Q004C92631303063Q008E2FD02F228403043Q00F59C285003063Q003C96DE64623B03043Q00461E650703073Q0051255C3736BBDA03043Q0003669F6503053Q00E16024CD5703043Q00EA926E2803073Q006989C622191C2F03043Q00129D6D2403053Q00A071C9211603043Q00D76C9EF603063Q00CDB438CCC7C903043Q0080EA0E4A03043Q0078E3BE5C03043Q003E7E332A03083Q00825D3C7F1B433CB903043Q004B10141C03073Q001D2852582E802303043Q003867E64C03063Q00D85B25B47D6103043Q0026542E9103053Q003745167CA303093Q004D61784865616C746803043Q006870426703053Q006870426172030C3Q004573704865616C7468426172026Q001840026Q001040027Q004003063Q00436F6C6F723303073Q0066726F6D52474203053Q00666C2Q6F72025Q00E06F40025Q00A06E40026Q004E40026Q00694003053Q0061726D426703063Q0061726D426172030B3Q0045737041726D6F72426172026Q00084003043Q006E616D6503073Q004573704E616D6503043Q0054657874030B3Q00446973706C61794E616D6503043Q004E616D6503043Q00696E666F03093Q00457370576561706F6E030B3Q0045737044697374616E636503063Q00737472696E6703063Q00666F726D617403053Q00439658E5E203083Q009418B33C88BF113003053Q007461626C6503063Q00636F6E63617403013Q002003053Q00576869746503063Q007374617475732Q033Q009964D603053Q0096D24A99C02Q033Q00C1E41303073Q00D483A858EA151A03043Q006646ACBB03063Q00472514E9EC5803093Q0045737053746174757303013Q005B03013Q007C03013Q005D026Q002E4003063Q00747261636572030A3Q0045737054726163657273011F053Q00F800015Q0006240001000400010001000476012Q000400012Q0043012Q00014Q00F8000100013Q0020290001000100010006240001000900010001000476012Q000900012Q0043012Q00014Q00F8000200024Q008500038Q0002000200014Q000200033Q00202Q00020002000200062Q0002001300013Q000476012Q001300012Q00F8000200033Q0020290002000200040010B12Q01000300022Q00F8000200043Q0006A90002001800013Q000476012Q001800012Q00F8000200043Q0020290002000200050006A90002004200013Q000476012Q004200010020640003000200062Q003A010500053Q00122Q000600073Q00122Q000700086Q000500076Q00033Q00020006A90003004200013Q000476012Q004200012Q00F8000400033Q0020290004000400090006A90004004200013Q000476012Q0042000100202900040003000A000E43000B004200010004000476012Q0042000100202900040003000A002658010400420001000C000476012Q0042000100206400040002000D2Q003A010600053Q00122Q0007000E3Q00122Q0008000F6Q000600086Q00043Q00020006A90004003C00013Q000476012Q003C000100206400050004000D2Q00AF000700053Q00122Q000800103Q00122Q000900116Q000700096Q00053Q000200062Q0005004200010001000476012Q004200012Q00F8000500064Q008A010600024Q004C0005000200020006240005004200010001000476012Q004200010030520103000A000C2Q00F8000300033Q0020290003000300120006A90003004A00013Q000476012Q004A00012Q00F8000300074Q00F8000400033Q0020290004000400132Q004C0003000200020006240003005100010001000476012Q005100012Q0027010400044Q007B000400084Q0027010400044Q007B000400093Q000476012Q00E400012Q00F8000400033Q0020290004000400140006A90004005800013Q000476012Q005800012Q00F8000400083Q0006240004005900010001000476012Q005900012Q0027010400044Q00F80005000A4Q0010000600033Q00202Q0006000600154Q000700033Q00202Q0007000700164Q000800033Q00202Q0008000800174Q000900033Q00202Q0009000900184Q000A00033Q00202Q000A000A00194Q000B00033Q00202Q000B000B001A4Q000C00033Q00202Q000C000C001B4Q000D00033Q00202Q000D000D001C4Q000E00033Q00202Q000E000E001D4Q000F00046Q0005000F00024Q000500093Q00062Q0005007400013Q000476012Q0074000100202900060005001E0006240006007500010001000476012Q007500012Q0027010600064Q007B000600083Q0006A9000500E400013Q000476012Q00E400012Q00F8000600033Q00202900060006001F000624000600E400010001000476012Q00E400012Q00F80006000B3Q0020D100070005001E00202Q00080005002000202Q0009000500214Q000A00033Q00202Q000A000A00224Q000B00033Q00202Q000B000B00234Q000C00033Q00202Q000C000C00244Q000D00033Q002029000D000D00252Q004F000E00033Q00202Q000E000E00264Q000F00033Q00202Q000F000F002700202Q000F000F00284Q0006000F00024Q000700033Q00200B0007000700294Q000800053Q00122Q0009002A3Q00122Q000A002B6Q0008000A000200062Q000700BA00010008000476012Q00BA000100123F0007002C3Q00202900070007002D00202900080001002C00202900080008002E2Q008A010900064Q00BB0007000900022Q00F8000800033Q00202900080008002F0026EA000800A200010030000476012Q00A200010010B12Q01002C0007000476012Q00E4000100123F000800313Q00202900080008003200123F000900313Q0020290009000900330006B0000A00A900013Q000476012Q00A900010012B3000A00344Q008B000A000A4Q0030010B00033Q00202Q000B000B002F00102Q000B0035000B4Q000A000A000B4Q00090002000200102Q00090030000900122Q000A00363Q00122Q000B00306Q0008000B000200202Q00090001002C00202Q0009000900374Q000B00076Q000C00086Q0009000C000200102Q0001002C000900044Q00E400012Q00F8000700033Q00200B0007000700294Q000800053Q00122Q000900383Q00122Q000A00396Q0008000A000200062Q000700E400010008000476012Q00E4000100123F0007003A3Q0012730108003B6Q0007000200024Q000800053Q00122Q0009003C3Q00122Q000A003D6Q0008000A000200062Q000700E400010008000476012Q00E4000100206400070001003E2Q008A010900064Q006F0107000900080006A9000800E400013Q000476012Q00E400012Q00F80009000C3Q00207F01090009003F4Q00090002000200202Q000A0007004000202Q000B000900404Q000A000A000B00202Q000B0007004100202Q000C000900414Q000B000B000C00122Q000C00313Q00202Q000C000C00424Q000D00033Q00202Q000D000D002F00202Q000D000D004300122Q000E00306Q000C000E000200122Q000D003B6Q000E000A000C4Q000F000B000C4Q000D000F00012Q00F8000400033Q0020290004000400440006A9000400ED00013Q000476012Q00ED00012Q00F80004000D4Q000A00056Q002A0004000200062Q007B0006000E3Q000476012Q00EF00012Q0027010400044Q007B0004000E4Q00F8000400093Q000624000400F300010001000476012Q00F300012Q00F80004000E3Q0006A9000400F800013Q000476012Q00F8000100202900050004001E000624000500F900010001000476012Q00F900012Q0027010500054Q00F80006000C3Q0020D200060006003F4Q00060002000200122Q000700453Q00202Q00070007004600062Q0007000B2Q010001000476012Q000B2Q0100123F000700453Q0020290007000700470006240007000B2Q010001000476012Q000B2Q012Q00F80007000C3Q00204500070007004800122Q000800493Q00202Q00080008004800202Q00080008004A00062Q000700142Q010008000476012Q00142Q0100202900070001004B0012720108004C3Q00202Q00080008004D00202Q00090007004000202Q00090009004E00202Q000A0007004100202Q000A000A004E4Q0008000A00024Q000600084Q00F80007000F4Q00F8000800033Q00202900080008004F2Q00570007000700080006240007001C2Q010001000476012Q001C2Q012Q00F80007000F3Q0020290007000700502Q00F80008000F4Q00F8000900033Q0020290009000900512Q0057000800080009000624000800242Q010001000476012Q00242Q012Q00F80008000F3Q0020290008000800522Q00F8000900033Q0020290009000900530006A9000900322Q013Q000476012Q00322Q0100123F000900313Q00204B0009000900324Q000A00033Q00202Q000A000A005400202Q000A000A002800122Q000B00553Q00122Q000C00436Q0009000C000200062Q0009003A2Q010001000476012Q003A2Q0100123F000900313Q0020290009000900322Q00F8000A00033Q002029000A000A005400200F000A000A00280012B3000B00563Q0012B3000C00304Q00BB0009000C00022Q00F8000A00103Q0006A9000A005B2Q013Q000476012Q005B2Q012Q00F8000A00104Q00F8000B00033Q002029000B000B00580006A9000B00482Q013Q000476012Q00482Q012Q00F8000B00033Q002029000B000B0012000624000B00482Q010001000476012Q00482Q012Q00F8000B00033Q002029000B000B00590010B1010A0057000B2Q00F8000A00103Q002029000A000A00570006A9000A005B2Q013Q000476012Q005B2Q012Q00F8000A00103Q001047010A002E00064Q000A00106Q000B00033Q00202Q000B000B001500102Q000A005A000B4Q000A00103Q00102Q000A005B00074Q000A00106Q000B00033Q00202Q000B000B005300102Q000A005C000B4Q000A00103Q00102Q000A005D00092Q00F8000A00113Q0006A9000A007C2Q013Q000476012Q007C2Q012Q00F8000A00114Q00F8000B00033Q002029000B000B005E0006A9000B00692Q013Q000476012Q00692Q012Q00F8000B00033Q002029000B000B0044000624000B00692Q010001000476012Q00692Q012Q00F8000B00033Q002029000B000B00590010B1010A0057000B2Q00F8000A00113Q002029000A000A00570006A9000A007C2Q013Q000476012Q007C2Q012Q00F8000A00113Q001047010A002E00064Q000A00116Q000B00033Q00202Q000B000B005F00102Q000A005A000B4Q000A00113Q00102Q000A005B00084Q000A00116Q000B00033Q00202Q000B000B005300102Q000A005C000B4Q000A00113Q00102Q000A005D00092Q00F8000A00123Q0006A9000A00B82Q013Q000476012Q00B82Q012Q00F8000A00033Q002029000A000A00600006A9000A00B62Q013Q000476012Q00B62Q010006A9000400B62Q013Q000476012Q00B62Q01002029000A000400210006A9000A00B62Q013Q000476012Q00B62Q012Q00F8000A000B3Q002008010B0004001E00202Q000C0004002000202Q000D000400214Q000E00033Q00202Q000E000E00224Q000F00033Q00202Q000F000F00234Q001000033Q00202Q0010001000244Q001100033Q00202Q0011001100254Q001200033Q00202Q0012001200264Q001300033Q00202Q00130013002700202Q0013001300284Q000A0013000200202Q000B0001003E4Q000D000A6Q000B000D000C00062Q000C00B32Q013Q000476012Q00B32Q012Q00F8000D00123Q001007000D006100064Q000D00123Q00122Q000E004C3Q00202Q000E000E004D00202Q000F000B004000202Q0010000B00414Q000E0010000200102Q000D0062000E4Q000D00126Q000E00093Q00062Q000E00AE2Q013Q000476012Q00AE2Q010006B0000E00AF2Q010007000476012Q00AF2Q012Q008A010E00083Q0010B1010D005B000E2Q00F8000D00123Q003052010D00570063000476012Q00B82Q012Q00F8000D00123Q003052010D00570064000476012Q00B82Q012Q00F8000A00123Q003052010A005700642Q00F8000A00133Q0006A9000A00EE2Q013Q000476012Q00EE2Q012Q00F8000A00033Q002029000A000A00650006A9000A00EC2Q013Q000476012Q00EC2Q010006A9000400EC2Q013Q000476012Q00EC2Q01002029000A000400210006A9000A00EC2Q013Q000476012Q00EC2Q012Q00F8000A000B3Q002008010B0004001E00202Q000C0004002000202Q000D000400214Q000E00033Q00202Q000E000E00224Q000F00033Q00202Q000F000F00234Q001000033Q00202Q0010001000244Q001100033Q00202Q0011001100254Q001200033Q00202Q0012001200264Q001300033Q00202Q00130013002700202Q0013001300284Q000A0013000200202Q000B0001003E4Q000D000A6Q000B000D000C00062Q000C00E92Q013Q000476012Q00E92Q012Q00F8000D00133Q0012AD000E004C3Q00202Q000E000E004D00202Q000F000B004000202Q0010000B00414Q000E0010000200102Q000D002E000E4Q000D00136Q000E000F3Q00202Q000E000E005200102Q000D005B000E2Q00F8000D00133Q003052010D00570063000476012Q00EE2Q012Q00F8000D00133Q003052010D00570064000476012Q00EE2Q012Q00F8000A00133Q003052010A005700640006F2000A00F62Q010002000476012Q00F62Q01002064000A0002000D2Q003A010C00053Q00122Q000D00663Q00122Q000E00676Q000C000E6Q000A3Q000200123F000B00684Q0028000C00143Q00202Q000C000C00694Q000C000D6Q000B3Q000D00044Q001C05012Q00F8001000043Q00060E010F001C05010010000476012Q001C05012Q00F8001000154Q008A0111000F3Q00060E010F000402010005000476012Q000402012Q002601126Q000A001200014Q00260010001200014Q001000166Q00100010000F4Q001100033Q00202Q00110011006A00062Q0011000F02013Q000476012Q000F02012Q00F8001100173Q0006240011001502010001000476012Q001502010006A90010001C05013Q000476012Q001C05012Q00F8001100184Q008A011200104Q0077011100020001000476012Q001C05010020290011000F00050006F20012001E02010011000476012Q001E02010020640012001100062Q003A011400053Q00122Q0015006B3Q00122Q0016006C6Q001400166Q00123Q00020006F20013002602010011000476012Q0026020100206400130011000D2Q003A011500053Q00122Q0016006D3Q00122Q0017006E6Q001500176Q00133Q00020006F20014002E02010011000476012Q002E020100206400140011000D2Q003A011600053Q00122Q0017006F3Q00122Q001800706Q001600186Q00143Q00020006A90011003502013Q000476012Q003502012Q00F8001500064Q008A011600114Q004C0015000200020006240015003602010001000476012Q003602012Q000A00156Q00F8001600194Q008A0117000F4Q004C0016000200020006F20017005002010011000476012Q005002010006F20017005002010012000476012Q005002010006F20017005002010013000476012Q00500201002029001700120071000E43000B004E02010017000476012Q004E02012Q00F8001700033Q0020290017001700720006240017004802010001000476012Q004802010006240015004E02010001000476012Q004E02012Q00F8001700033Q0020290017001700730006A90017004F02013Q000476012Q004F02012Q0088001700163Q000476012Q005002012Q002601176Q000A001700013Q0006A90017005A02013Q000476012Q005A02010006A9000A005A02013Q000476012Q005A020100202900180013002E0020290019000A002E2Q002Q0118001800190020290018001800740006240018006502010001000476012Q006502010006A90017006302013Q000476012Q0063020100202900180013002E00206001190001002C00202Q00190019002E4Q00180018001900202Q00180018007400062Q0018006502010001000476012Q0065020100123F001800313Q0020290018001800750006A90017006B02013Q000476012Q006B02012Q00F8001900033Q0020290019001900760006C90019007102010018000476012Q007102010006A90010001C05013Q000476012Q001C05012Q00F8001900184Q008A011A00104Q0077011900020001000476012Q001C05010006A90014007602013Q000476012Q0076020100202900190014002E0006240019007702010001000476012Q0077020100202900190013002E00123F001A00773Q0020B8001A001A004D00122Q001B000B3Q00122Q001C00783Q00122Q001D000B6Q001A001D00024Q00190019001A00202Q001A0013002E00122Q001B00773Q00202Q001B001B004D00122Q001C000B3Q00122Q001D00793Q00122Q001E000B6Q001B001E00024Q001A001A001B00202Q001B0001003E4Q001D00196Q001B001D001C00202Q001D0001003E4Q001F001A6Q001D001F001E00202Q001F0001003E00202Q00210013002E4Q001F0021002000062Q0020009402013Q000476012Q009402010020290021001F007A000E0B010B009A02010021000476012Q009A02010006A90010001C05013Q000476012Q001C05012Q00F8002100184Q008A012200104Q0077012100020001000476012Q001C0501000624001000A002010001000476012Q00A002012Q00F80021001A4Q008A0122000F4Q004C0021000200022Q008A011000213Q00123F002100313Q00202900210021004200123F002200313Q00202900220022007B0020290023001D00410020290024001B00412Q002Q0123002300242Q004C0022000200020012B30023007C4Q00BB00210023000200202C01220021007D0020290023001F004000202C01240022004E2Q002Q0123002300240020290024001B0041000624001C00B502010001000476012Q00B502010006A9001E00B502013Q000476012Q00B502010020290025001D00412Q002Q0124002500212Q00F80025000F3Q002029002500250050000615000F00BC02010005000476012Q00BC02012Q00F80026000F3Q002029002500260052000476012Q00C502010006A9001500C102013Q000476012Q00C102012Q00F80026000F3Q00202900250026007E000476012Q00C502010006A9001600C502013Q000476012Q00C502012Q00F80026000F3Q00202900250026007F2Q00F8002600033Q0020290026002600800006A9002600CB02013Q000476012Q00CB02012Q00F8002600033Q0020290026002600812Q00F8002700033Q0020290027002700800006A9002700D202013Q000476012Q00D202012Q00F8002700033Q0020290027002700812Q0088002700273Q0020290028001000820006A9002800E702013Q000476012Q00E7020100202900280010008200101301280057002700202Q00280010008200122Q0029004C3Q00202Q00290029004D4Q002A00236Q002B00246Q0029002B000200102Q0028002E002900202Q00280010008200122Q0029004C3Q00202Q00290029004D4Q002A00226Q002B00216Q0029002B000200102Q0028008300290020290028001000820010B10128005B00250020290028001000840006A9002800FA02013Q000476012Q00FA020100202900280010008400101301280057002700202Q00280010008400122Q0029004C3Q00202Q00290029004D4Q002A00236Q002B00246Q0029002B000200102Q0028002E002900202Q00280010008400122Q0029004C3Q00202Q00290029004D4Q002A00226Q002B00216Q0029002B000200102Q00280083002900123F002800313Q00206501280028004200202Q00290022008500122Q002A00866Q0028002A000200062Q002600A103013Q000476012Q00A10301002029002900100087001229012A004C3Q00202Q002A002A004D4Q002B00236Q002C00246Q002A002C000200102Q00290061002A00202Q00290010008700122Q002A004C3Q00202Q002A002A004D4Q002B002300284Q002C00246Q002A002C000200102Q00290062002A00202Q00290010008800122Q002A004C3Q00202Q002A002A004D4Q002B00236Q002C00246Q002A002C000200102Q00290061002A00202Q00290010008800122Q002A004C3Q00202Q002A002A004D4Q002B00236Q002C002400284Q002A002C000200102Q00290062002A00202Q00290010008900122Q002A004C3Q00202Q002A002A004D4Q002B002300224Q002C00246Q002A002C000200102Q00290061002A00202Q00290010008900122Q002A004C3Q00202Q002A002A004D4Q002B002300224Q002B002B00284Q002C00246Q002A002C000200102Q00290062002A00202Q00290010008A00122Q002A004C3Q00202Q002A002A004D4Q002B002300224Q002C00246Q002A002C000200102Q00290061002A00202Q00290010008A00122Q002A004C3Q00202Q002A002A004D4Q002B002300224Q002C002400284Q002A002C000200102Q00290062002A00202Q00290010008B00122Q002A004C3Q00202Q002A002A004D4Q002B00236Q002C002400214Q002A002C000200102Q00290061002A00202Q00290010008B00122Q002A004C3Q00202Q002A002A004D4Q002B002300284Q002C002400214Q002A002C000200102Q00290062002A00202Q00290010008C00122Q002A004C3Q00202Q002A002A004D4Q002B00236Q002C002400214Q002A002C000200102Q00290061002A00202Q00290010008C00122Q002A004C3Q00202Q002A002A004D2Q008A012B00234Q00F3002C002400214Q002C002C00284Q002A002C000200102Q00290062002A00202Q00290010008D00122Q002A004C3Q00202Q002A002A004D4Q002B002300224Q002C002400214Q002A002C000200102Q00290061002A00202Q00290010008D00122Q002A004C3Q00202Q002A002A004D4Q002B002300224Q002B002B00284Q002C002400214Q002A002C000200102Q00290062002A00202Q00290010008E00122Q002A004C3Q00202Q002A002A004D4Q002B002300224Q002C002400214Q002A002C000200102Q00290061002A00202Q00290010008E00122Q002A004C3Q00202Q002A002A004D4Q002B002300224Q002C002400214Q002C002C00284Q002A002C000200102Q00290062002A00122Q002900686Q002A00076Q002B00053Q00122Q002C008F3Q00122Q002D00906Q002B002D00024Q002C00053Q00122Q002D00913Q00122Q002E00926Q002C002E00024Q002D00053Q00122Q002E00933Q00122Q002F00946Q002D002F00024Q002E00053Q00122Q002F00953Q00122Q003000966Q002E003000024Q002F00053Q00122Q003000973Q00122Q003100986Q002F003100024Q003000053Q00122Q003100993Q00122Q0032009A6Q0030003200024Q003100053Q00122Q0032009B3Q00122Q0033009C6Q0031003300024Q003200053Q00122Q0033009D3Q00122Q0034009E6Q003200346Q002A3Q00012Q002A00290002002B000476012Q009E03012Q0057002E0010002D0010B1012E005B00252Q0057002E0010002D003052012E005700630006EC0029009A03010002000476012Q009A0301000476012Q00CD030100123F002900684Q0019002A00076Q002B00053Q00122Q002C009F3Q00122Q002D00A06Q002B002D00024Q002C00053Q00122Q002D00A13Q00122Q002E00A26Q002C002E00024Q002D00053Q00122Q002E00A33Q00122Q002F00A46Q002D002F00024Q002E00053Q00122Q002F00A53Q00122Q003000A66Q002E003000024Q002F00053Q00122Q003000A73Q00122Q003100A86Q002F003100024Q003000053Q00122Q003100A93Q00122Q003200AA6Q0030003200024Q003100053Q00122Q003200AB3Q00122Q003300AC6Q0031003300024Q003200053Q00122Q003300AD3Q00122Q003400AE6Q003200346Q002A3Q00012Q002A00290002002B000476012Q00CB03012Q0057002E0010002D0006A9002E00CB03013Q000476012Q00CB03012Q0057002E0010002D003052012E005700640006EC002900C603010002000476012Q00C6030100123F002900313Q00206600290029003200202Q002A0012007100122Q002B00313Q00202Q002B002B004200202Q002C001200AF00122Q002D00306Q002B002D00024Q002A002A002B00122Q002B000B3Q00122Q002C00304Q00BB0029002C000200123F002A00313Q002029002A002A00422Q002F012B002100290012B3002C00304Q00BB002A002C0002002029002B001000B00006A9002B001C04013Q000476012Q001C0401002029002B001000B10006A9002B001C04013Q000476012Q001C0401002029002B001000B02Q003C012C00033Q00202Q002C002C00B200102Q002B0057002C00202Q002B001000B14Q002C00033Q00202Q002C002C00B200102Q002B0057002C4Q002B00033Q00202Q002B002B00B200062Q002B001C04013Q000476012Q001C0401002029002B001000B0001203002C004C3Q00202Q002C002C004D00202Q002D002300B300202Q002E002400304Q002C002E000200102Q002B002E002C00202Q002B001000B000122Q002C004C3Q00202Q002C002C004D00122Q002D00B43Q00202Q002E002100B54Q002C002E000200102Q002B0083002C00202Q002B001000B100122Q002C004C3Q00202Q002C002C004D00202Q002D002300864Q002E0021002A4Q002E0024002E4Q002C002E000200102Q002B002E002C00202Q002B001000B100122Q002C004C3Q00202Q002C002C004D00122Q002D00B56Q002E002A6Q002C002E000200102Q002B0083002C00202Q002B001000B100122Q002C00B63Q00202Q002C002C00B700122Q002D00313Q00202Q002D002D00B800102Q002E0030002900202Q002E002E00B94Q002D0002000200122Q002E00313Q00202Q002E002E00B800202Q002F002900BA4Q002E0002000200122Q002F00BB6Q002C002F000200102Q002B005B002C2Q00F8002B001B4Q002E002C00116Q002B0002000200122Q002C00313Q00202Q002C002C003200202Q002D002B00BC00122Q002E000B3Q00122Q002F00306Q002C002F000200202Q002D001000BD00062Q002D005D04013Q000476012Q005D0401002029002D001000BE0006A9002D005D04013Q000476012Q005D04012Q00F8002D00033Q002029002D002D00BF0006A9002D003304013Q000476012Q00330401000E0B010B00320401002B000476012Q003204012Q0026012D6Q000A002D00013Q002029002E001000BD0010B1012E0057002D002029002E001000BE0010B1012E0057002D0006A9002D005D04013Q000476012Q005D040100123F002E00313Q0020D4002E002E00424Q002F0021002C00122Q003000306Q002E0030000200202Q002F001000BD00122Q0030004C3Q00202Q00300030004D4Q00310023002200202Q0031003100B500202Q0032002400304Q00300032000200102Q002F002E003000202Q002F001000BD00122Q0030004C3Q00202Q00300030004D00122Q003100B43Q00202Q0032002100B54Q00300032000200102Q002F0083003000202Q002F001000BE00122Q0030004C3Q00202Q00300030004D4Q00310023002200202Q0031003100C04Q00320021002E4Q0032002400324Q00300032000200102Q002F002E003000202Q002F001000BE00122Q0030004C3Q00202Q00300030004D00122Q003100B56Q0032002E6Q00300032000200102Q002F00830030002029002D001000C10006A9002D007704013Q000476012Q00770401002029002D001000C12Q00F1002E00033Q00202Q002E002E00C200102Q002D0057002E4Q002D00033Q00202Q002D002D00C200062Q002D007704013Q000476012Q00770401002029002D001000C1002029002E000F00C4000624002E006D04010001000476012Q006D0401002029002E000F00C50010B1012D00C3002E00201E002D001000C100122Q002E004C3Q00202Q002E002E004D00202Q002F001F004000202Q00300024000C4Q002E0030000200102Q002D002E002E00202Q002D001000C100102Q002D005B0025002029002D001000C60006A9002D00B504013Q000476012Q00B504012Q009D002D6Q00F8002E00033Q002029002E002E00C70006A9002E008804013Q000476012Q008804012Q00F8002E001C4Q008A012F00114Q004C002E000200020006A9002E008804013Q000476012Q008804012Q00FC002F002D3Q002022002F002F00300020290030002E00C52Q0058002D002F00302Q00F8002E00033Q002029002E002E00C80006A9002E009A04013Q000476012Q009A04012Q00FC002E002D3Q002097002E002E003000122Q002F00C93Q00202Q002F002F00CA4Q003000053Q00122Q003100CB3Q00122Q003200CC6Q00300032000200122Q003100313Q00202Q0031003100B84Q003200186Q003100326Q002F3Q00024Q002D002E002F2Q00FC002E002D3Q000E43000B00B30401002E000476012Q00B30401002029002E001000C60012B9002F00CD3Q00202Q002F002F00CE4Q0030002D3Q00122Q003100CF6Q002F0031000200102Q002E00C3002F00202Q002E001000C600122Q002F004C3Q00202Q002F002F004D00202Q0030001F00402Q007B0131002400210020220031003100B52Q00BB002F003100020010B1012E002E002F002029002E001000C62Q00F8002F000F3Q002029002F002F00D00010B1012E005B002F002029002E001000C6003052012E00570063000476012Q00B50401002029002E001000C6003052012E00570064002029002D001000D10006A9002D00FF04013Q000476012Q00FF04012Q009D002D5Q0006A9001500C204013Q000476012Q00C204012Q00FC002E002D3Q0020AC002E002E00304Q002F00053Q00122Q003000D23Q00122Q003100D36Q002F003100024Q002D002E002F2Q00F8002E001D4Q008A012F00114Q004C002E000200020006A9002E00CE04013Q000476012Q00CE04012Q00FC002E002D3Q0020AC002E002E00304Q002F00053Q00122Q003000D43Q00122Q003100D56Q002F003100024Q002D002E002F0006A9001600D704013Q000476012Q00D704012Q00FC002E002D3Q0020AC002E002E00304Q002F00053Q00122Q003000D63Q00122Q003100D76Q002F003100024Q002D002E002F2Q00F8002E00033Q002029002E002E00D80006A9002E00FD04013Q000476012Q00FD04012Q00FC002E002D3Q000E43000B00FD0401002E000476012Q00FD0401002029002E001000D1001211002F00D93Q00122Q003000CD3Q00202Q0030003000CE4Q0031002D3Q00122Q003200DA6Q00300032000200122Q003100DB6Q002F002F003100102Q002E00C3002F00202Q002E001000D100122Q002F004C3Q00202Q002F002F004D00202Q0030001F00404Q00310024002100202Q0031003100DC4Q002F0031000200102Q002E002E002F00202Q002E001000D100062Q001500F704013Q000476012Q00F704012Q00F8002F000F3Q002029002F002F007E000624002F00F904010001000476012Q00F904012Q00F8002F000F3Q002029002F002F00520010B1012E005B002F002029002E001000D1003052012E00570063000476012Q00FF0401002029002E001000D1003052012E00570064002029002D001000DD0006A9002D001C05013Q000476012Q001C0501002029002D001000DD2Q00F1002E00033Q00202Q002E002E00DE00102Q002D0057002E4Q002D00033Q00202Q002D002D00DE00062Q002D001C05013Q000476012Q001C0501002029002D0001004B002028012E001000DD00122Q002F004C3Q00202Q002F002F004D00202Q0030002D004000202Q00300030004E00202Q0031002D00414Q002F0031000200102Q002E0061002F00202Q002E001000DD00122Q002F004C3Q00202Q002F002F004D00202Q0030001F00404Q0031002400214Q002F0031000200102Q002E0062002F00202Q002E001000DD00102Q002E005B00250006EC000B00FC2Q010002000476012Q00FC2Q012Q0043012Q00017Q008E3Q00030A3Q0046752Q6C627269676874030A3Q004272696768746E652Q73029A5Q99014003093Q00436C6F636B54696D65026Q002C4003073Q00416D6269656E7403063Q00436F6C6F723303073Q0066726F6D524742025Q00A06440030E3Q004F7574642Q6F72416D6269656E74030D3Q00476C6F62616C536861646F7773010003053Q004E6F466F6703063Q00466F67456E64025Q006AF84003093Q00416E7469426C696E64030E3Q0046696E6446697273744368696C64030F3Q00FD43A00645FE7F4CDF47A9344CF95E03083Q003CAD26D076208C2C2Q033Q00497341030A3Q00633EF4C105C94737E2C703063Q00AF215281B34003073Q00456E61626C656403153Q0046696E6446697273744368696C644F66436C612Q7303093Q00DEE331D639A0C9FA3903063Q00D28E8F50AF5C030D3Q0094E8FAC88AEAE1C3BCE7D4D3B003043Q00A6D98993030B3Q00D3A662B6F454D0B360A7E803063Q002683C312C69103073Q0056697369626C65030B3Q0044DE33FF3D6750C43FEE3603063Q003433B65A8B5803093Q0043686172616374657203103Q00DEACDDE64DF9B0D4D54CF9ADE0E651E203053Q002396D9B087030B3Q00DB5F0F15524570FC532Q1F03073Q001699306B6C172303023Q006F7303053Q00636C6F636B03093Q00416E746953746F6D7003163Q00412Q73656D626C794C696E65617256656C6F6369747903073Q00566563746F723303043Q007A65726F03063Q00434672616D652Q033Q006E6577028Q00026Q0032C0030A3Q004175746F52656C6F6164026Q00E83F03043Q002F88B61503083Q00896EE5DB7A1F152103063Q0028B83474374F03083Q001E7ADD581B562B4403053Q0056616C7565030A3Q004669726553657276657203063Q000A2DE789392C03043Q00E658488B03093Q004175746F53746F6D7002EC51B81E85EBD13F03093Q0053A0021A0003517CB303073Q003812D4767B63682Q0103063Q00697061697273030A3Q00476574506C6179657273030A3Q002BF9E8D6CDEA11FBEBDC03063Q00BE7E8998B3BF03104Q00177FCAA44F210640C4A554180360DF03063Q0020486212ABCA03083Q00506F736974696F6E03093Q004D61676E6974756465026Q00224003053Q00379C3D79E703053Q009764E8521403083Q00436173684175726103043Q007479706503113Q0066697265636C69636B6465746563746F7203083Q0079CCF80B6BD0F90603043Q00681FB996026Q00D03F03073Q00F5BEFDF8F5C9E403083Q00A0BCD9939787AC8003043Q002BCF1FE003063Q00A96FBD70905A030B3Q004765744368696C6472656E03083Q00EF8236A88F811B9603083Q00E2ADE345CDDFE06903043Q004E616D6503093Q0075312C5ED63F4A313203063Q007B385E423BAF030D3Q00436173684175726152616E6765030D3Q00D94F7AE211DA84EE4670F515EC03073Q00E19A2313817A9E03053Q007063612Q6C030E3Q005472692Q676572456E61626C6564030A3Q005472692Q6765724B6579025Q00408F40030E3Q005472692Q67657244656C61794D7303043Q007B0DE65803083Q00543A608B379587B003103Q002037AC0F5AC630141CAC0F42CB31043103073Q005E735FC3602EAF030B3Q0067657443616E53682Q6F7403083Q00455E313E3A2488EE03083Q0080232B5F5D4E4DE7030D3Q0043752Q72656E7443616D65726103103Q005363722Q656E506F696E74546F52617903103Q004765744D6F7573654C6F636174696F6E03013Q005803013Q005903023Q005F47030F3Q004D6F62696C6553686966744C6F636B030D3Q004D6F626C6541696D696E67496E030D3Q004D6F7573654265686176696F7203043Q00456E756D030A3Q004C6F636B43656E7465722Q033Q00526179030A3Q004C2Q6F6B566563746F72030D3Q0052617963617374506172616D73030A3Q0046696C7465725479706503113Q005261796361737446696C7465725479706503073Q004578636C75646503073Q008D1A383B057BAD03073Q00C9C47D5654771E026Q00F03F031A3Q0046696C74657244657363656E64616E7473496E7374616E63657303073Q005261796361737403063Q004F726967696E03093Q00446972656374696F6E026Q00894003083Q00496E7374616E636503183Q0046696E644669727374416E636573746F724F66436C612Q7303053Q00EEE100BACF03043Q00DFA38E6403163Q00476574506C6179657246726F6D436861726163746572030F3Q005472692Q676572486561644F6E6C7903043Q00AA13C2B503053Q00D8E276A3D103083Q00416374697661746503043Q007461736B03053Q0064656C617902B81E85EB51B89E3F0138023Q00F800015Q0006240001000400010001000476012Q000400012Q0043012Q00014Q00F8000100014Q008500028Q0001000200014Q000100023Q00202Q00010001000100062Q0001002100013Q000476012Q002100012Q00F8000100033Q0030500001000200034Q000100033Q00302Q0001000400054Q000100033Q00122Q000200073Q00202Q00020002000800122Q000300093Q00122Q000400093Q00122Q000500096Q00020005000200102Q0001000600024Q000100033Q00122Q000200073Q00202Q00020002000800122Q000300093Q00122Q000400093Q00122Q000500096Q00020005000200102Q0001000A00024Q000100033Q00302Q0001000B000C2Q00F8000100023Q00202900010001000D0006A90001002700013Q000476012Q002700012Q00F8000100033Q0030522Q01000E000F2Q00F8000100023Q0020290001000100100006A90001006C00013Q000476012Q006C00012Q00F8000100033Q0020DA0001000100114Q000300043Q00122Q000400123Q00122Q000500136Q000300056Q00013Q00020006A90001004000013Q000476012Q004000010020640002000100142Q003A010400043Q00122Q000500153Q00122Q000600166Q000400066Q00023Q00020006A90002004000013Q000476012Q004000010020290002000100170006A90002004000013Q000476012Q004000010030522Q010017000C2Q00F8000200053Q0006A90002004A00013Q000476012Q004A00012Q00F8000200053Q0020DA0002000200184Q000400043Q00122Q000500193Q00122Q0006001A6Q000400066Q00023Q00020006F20003005200010002000476012Q005200010020640003000200112Q003A010500043Q00122Q0006001B3Q00122Q0007001C6Q000500076Q00033Q00020006A90003006C00013Q000476012Q006C00010020640004000300112Q003A010600043Q00122Q0007001D3Q00122Q0008001E6Q000600086Q00043Q00020006A90004006000013Q000476012Q0060000100202900050004001F0006A90005006000013Q000476012Q006000010030520104001F000C0020640005000300112Q003A010700043Q00122Q000800203Q00122Q000900216Q000700096Q00053Q00020006A90005006C00013Q000476012Q006C000100202900060005001F0006A90006006C00013Q000476012Q006C00010030520105001F000C2Q00F8000100053Q0006A90001007100013Q000476012Q007100012Q00F8000100053Q0020290001000100220006F20002007900010001000476012Q007900010020640002000100112Q003A010400043Q00122Q000500233Q00122Q000600246Q000400066Q00023Q00020006F20003008100010001000476012Q008100010020640003000100112Q003A010500043Q00122Q000600253Q00122Q000700266Q000500076Q00033Q000200123F000400273Q0020660104000400284Q0004000100024Q000500023Q00202Q00050005002900062Q0005009B00013Q000476012Q009B00010006A90002009B00013Q000476012Q009B00012Q00F8000500064Q008A010600014Q004C0005000200020006A90005009B00013Q000476012Q009B000100123F0005002B3Q00200701050005002C00102Q0002002A000500202Q00050002002D00122Q0006002D3Q00202Q00060006002E00122Q0007002F3Q00122Q000800303Q00122Q0009002F6Q0006000900024Q00050005000600102Q0002002D00052Q00F8000500023Q0020290005000500310006A9000500D000013Q000476012Q00D000012Q00F8000500073Q0006A9000500D000013Q000476012Q00D000010006A9000100D000013Q000476012Q00D000012Q00F8000500084Q002Q010500040005000E43003200D000010005000476012Q00D000012Q00F8000500094Q008A010600014Q004C0005000200020006F2000600B300010005000476012Q00B300010020640006000500112Q003A010800043Q00122Q000900333Q00122Q000A00346Q0008000A6Q00063Q00020006F2000700BB00010003000476012Q00BB00010020640007000300112Q003A010900043Q00122Q000A00353Q00122Q000B00366Q0009000B6Q00073Q00020006A9000500D000013Q000476012Q00D000010006A9000600D000013Q000476012Q00D000010020290008000600370026EA000800D00001002F000476012Q00D000010006A9000700C700013Q000476012Q00C7000100202900080007003700260E000800D00001000C000476012Q00D000012Q007B000400084Q00F8000800073Q0020640008000800382Q00F8000A00043Q0012B3000B00393Q0012B3000C003A4Q00BB000A000C00022Q008A010B00054Q00920108000B00012Q00F8000500023Q00202900050005003B0006A9000500292Q013Q000476012Q00292Q012Q00F8000500073Q0006A9000500292Q013Q000476012Q00292Q010006A9000200292Q013Q000476012Q00292Q010006A9000100292Q013Q000476012Q00292Q012Q00F8000500064Q008A010600014Q004C000500020002000624000500292Q010001000476012Q00292Q012Q00F80005000A4Q002Q010500040005000E43003C00292Q010005000476012Q00292Q010006F2000500EC00010003000476012Q00EC00010020640005000300112Q003A010700043Q00122Q0008003D3Q00122Q0009003E6Q000700096Q00053Q00020006A9000500F100013Q000476012Q00F100010020290006000500370026A9010600292Q01003F000476012Q00292Q0100123F000600404Q00280007000B3Q00202Q0007000700414Q000700086Q00063Q000800044Q00272Q012Q00F8000B00053Q00060E010A00272Q01000B000476012Q00272Q01002029000B000A00220006A9000B00272Q013Q000476012Q00272Q01002029000B000A00220020DA000C000B00114Q000E00043Q00122Q000F00423Q00122Q001000436Q000E00106Q000C3Q0002000624000C000C2Q010001000476012Q000C2Q01002064000C000B00112Q003A010E00043Q00122Q000F00443Q00122Q001000456Q000E00106Q000C3Q00020006A9000C00272Q013Q000476012Q00272Q012Q00F8000D00064Q008A010E000B4Q004C000D000200020006A9000D00272Q013Q000476012Q00272Q012Q00F8000D000C4Q008A010E000B4Q004C000D00020002000624000D00272Q010001000476012Q00272Q01002029000D000C0046002029000E000200462Q002Q010D000D000E002029000D000D00470026EA000D00272Q010048000476012Q00272Q012Q007B0004000A4Q00F8000D00073Q002064000D000D00382Q00F8000F00043Q0012B3001000493Q0012B30011004A4Q00FB000F00114Q005D000D3Q0001000476012Q00292Q010006EC000600F700010002000476012Q00F700012Q00F8000500023Q00202900050005004B0006A9000500792Q013Q000476012Q00792Q010006A9000200792Q013Q000476012Q00792Q0100123F0005004C3Q0012730106004D6Q0005000200024Q000600043Q00122Q0007004E3Q00122Q0008004F6Q00060008000200062Q000500792Q010006000476012Q00792Q012Q00F80005000D4Q002Q010500040005000E43005000792Q010005000476012Q00792Q012Q00F80005000E3Q00206C0105000500114Q000700043Q00122Q000800513Q00122Q000900526Q000700096Q00053Q000200062Q0006004B2Q010005000476012Q004B2Q010020640006000500112Q003A010800043Q00122Q000900533Q00122Q000A00546Q0008000A6Q00063Q00020006A9000600792Q013Q000476012Q00792Q0100123F000700403Q0020640008000600552Q00AA000800094Q004200073Q0009000476012Q00772Q01002064000C000B00142Q003A010E00043Q00122Q000F00563Q00122Q001000576Q000E00106Q000C3Q00020006A9000C00772Q013Q000476012Q00772Q01002029000C000B00582Q0082000D00043Q00122Q000E00593Q00122Q000F005A6Q000D000F000200062Q000C00772Q01000D000476012Q00772Q01002029000C000B0046002027000D000200464Q000C000C000D00202Q000C000C00474Q000D00023Q00202Q000D000D005B00062Q000C00772Q01000D000476012Q00772Q01002064000C000B00182Q003A010E00043Q00122Q000F005C3Q00122Q0010005D6Q000E00106Q000C3Q00020006A9000C00772Q013Q000476012Q00772Q012Q007B0004000D3Q001255010D005E3Q00122Q000E004D6Q000F000C6Q000D000F000100044Q00792Q010006EC000700522Q010002000476012Q00522Q012Q00F8000500023Q00202900050005005F0006A90005003702013Q000476012Q003702010006A90001003702013Q000476012Q003702012Q00F80005000F4Q00F8000600023Q0020290006000600602Q004C0005000200020006A90005003702013Q000476012Q003702012Q00F8000500104Q006D00050004000500202Q0005000500614Q000600023Q00202Q00060006006200062Q0006003702010005000476012Q003702012Q00F8000500094Q008A010600014Q004C0005000200020006A90005003602013Q000476012Q003602010020640006000500112Q003A010800043Q00122Q000900633Q00122Q000A00646Q0008000A6Q00063Q00020006A90006003602013Q000476012Q003602010020640006000500112Q003A010800043Q00122Q000900653Q00122Q000A00666Q0008000A6Q00063Q00020006A90006003602013Q000476012Q003602012Q00F8000600113Q0006A9000600B42Q013Q000476012Q00B42Q0100123F0006004C4Q00C7000700113Q00202Q0007000700674Q0006000200024Q000700043Q00122Q000800683Q00122Q000900696Q00070009000200062Q000600B42Q010007000476012Q00B42Q012Q00F8000600113Q0020290006000600672Q008A010700014Q004C000600020002000476012Q00B52Q012Q002601066Q000A000600013Q0006A90006003602013Q000476012Q003602012Q00F80007000E3Q00202900070007006A0006A90007003602013Q000476012Q0036020100206400080007006B2Q00BE000A00123Q00202Q000A000A006C4Q000A0002000200202Q000A000A006D4Q000B00123Q00202Q000B000B006C4Q000B0002000200202Q000B000B006E4Q0008000B000200122Q0009006F3Q00202Q00090009007000062Q000900D42Q010001000476012Q00D42Q0100123F0009006F3Q002029000900090071000624000900D42Q010001000476012Q00D42Q012Q00F8000900123Q00204500090009007200122Q000A00733Q00202Q000A000A007200202Q000A000A007400062Q000900DC2Q01000A000476012Q00DC2Q0100123F000900753Q00201001090009002E00202Q000A0007002D00202Q000A000A004600202Q000B0007002D00202Q000B000B00764Q0009000B00024Q000800093Q00123F000900773Q0020C000090009002E4Q00090001000200122Q000A00733Q00202Q000A000A007900202Q000A000A007A00102Q00090078000A4Q000A00016Q000B00016Q000A000100012Q00F8000B000E3Q0020DA000B000B00114Q000D00043Q00122Q000E007B3Q00122Q000F007C6Q000D000F6Q000B3Q00020006A9000B00F22Q013Q000476012Q00F22Q012Q00FC000C000A3Q002022000C000C007D2Q0058000A000C000B0010B10109007E000A2Q00A7000C000E3Q00202Q000C000C007F00202Q000E0008008000202Q000F0008008100202Q000F000F00824Q001000096Q000C0010000200062Q000C003602013Q000476012Q00360201002029000D000C00830006A9000D003602013Q000476012Q00360201002029000D000C008300206C010D000D00844Q000F00043Q00122Q001000853Q00122Q001100866Q000F00116Q000D3Q000200062Q000E000C0201000D000476012Q000C02012Q00F8000E000B3Q002064000E000E00872Q008A0110000D4Q00BB000E001000020006A9000E003602013Q000476012Q003602012Q00F8000F00053Q00060E010E00360201000F000476012Q003602012Q00F8000F00064Q008A0110000D4Q004C000F00020002000624000F003602010001000476012Q003602012Q00F8000F00134Q008A0110000D4Q004C000F00020002000624000F003602010001000476012Q003602012Q00F8000F00144Q008A0110000E4Q004C000F00020002000624000F003602010001000476012Q003602012Q00F8000F00023Q002029000F000F00880006A9000F002C02013Q000476012Q002C0201002029000F000C008300200B000F000F00584Q001000043Q00122Q001100893Q00122Q0012008A6Q00100012000200062Q000F003602010010000476012Q003602012Q007B000400103Q00208D000F0005008B4Q000F0002000100122Q000F008C3Q00202Q000F000F008D00122Q0010008E3Q00068401113Q000100022Q008A012Q00054Q008A012Q00014Q0092010F001100012Q003D01056Q0043012Q00013Q00013Q00023Q0003063Q00506172656E7403053Q007063612Q6C000D4Q00F87Q0006A93Q000C00013Q000476012Q000C00012Q00F87Q0020295Q00012Q00F8000100013Q0006153Q000C00010001000476012Q000C000100123F3Q00023Q0006842Q013Q000100012Q00F88Q0077012Q000200012Q0043012Q00013Q00013Q00013Q00030A3Q004465616374697661746500044Q00F87Q0020645Q00012Q0077012Q000200012Q0043012Q00017Q00073Q0003053Q007063612Q6C03063Q0069706169727303053Q007461626C6503053Q00636C65617203063Q0052656D6F766503053Q007061697273030D3Q0043752Q72656E7443616D65726100654Q00C69Q009Q009Q003Q00019Q008Q00029Q008Q00038Q00048Q0001000100123F3Q00013Q0006842Q013Q000100022Q00F83Q00054Q00F83Q00064Q00743Q000200016Q00078Q0001000100124Q00026Q000100088Q0002000200044Q001A000100123F000500013Q00068401060001000100012Q008A012Q00044Q00770105000200012Q003D01035Q0006EC3Q001500010002000476012Q0015000100123F3Q00033Q0020775Q00044Q000100088Q0002000100124Q00026Q000100098Q0002000200044Q002E00010006A90004002D00013Q000476012Q002D00010020290005000400050006A90005002D00013Q000476012Q002D000100123F000500013Q00068401060002000100012Q008A012Q00044Q00770105000200012Q003D01035Q0006EC3Q002400010002000476012Q0024000100123F3Q00033Q0020295Q00042Q00F8000100094Q0077012Q0002000100123F3Q00033Q0020295Q00042Q00F80001000A4Q0077012Q0002000100123F3Q00033Q0020775Q00044Q0001000B8Q0002000100124Q00066Q0001000C8Q0002000200044Q004700010006A90004004600013Q000476012Q0046000100123F000500013Q00068401060003000100012Q008A012Q00044Q00770105000200012Q003D01035Q0006EC3Q004000010002000476012Q0040000100123F3Q00033Q0020295Q00042Q00F80001000C4Q0077012Q000200012Q00F83Q000D3Q0006A93Q005600013Q000476012Q0056000100123F3Q00013Q0006842Q010004000100012Q00F83Q000D4Q0077012Q000200012Q0027017Q007B3Q000D3Q00123F3Q00013Q0006842Q010005000100022Q00F83Q000E4Q00F83Q000F4Q0077012Q000200012Q00F83Q00103Q0020295Q00070006A93Q006400013Q000476012Q0064000100123F3Q00013Q0006842Q010006000100022Q00F83Q00104Q00F83Q00114Q0077012Q000200012Q0043012Q00013Q00073Q00013Q0003143Q00556E62696E6446726F6D52656E6465725374657000054Q00DB7Q00206Q00014Q000200018Q000200016Q00017Q00013Q00030A3Q00446973636F2Q6E65637400044Q00F87Q0020645Q00012Q0077012Q000200012Q0043012Q00017Q00013Q0003063Q0052656D6F766500044Q00F87Q0020645Q00012Q0077012Q000200012Q0043012Q00017Q00013Q0003073Q0044657374726F7900044Q00F87Q0020645Q00012Q0077012Q000200012Q0043012Q00017Q00013Q0003073Q0044657374726F7900044Q00F87Q0020645Q00012Q0077012Q000200012Q0043012Q00017Q00073Q00030A3Q004272696768746E652Q7303093Q00436C6F636B54696D6503073Q00416D6269656E74030E3Q004F7574642Q6F72416D6269656E74030D3Q00476C6F62616C536861646F777303063Q00466F67456E6403083Q00466F675374617274001D4Q00BA9Q00000100013Q00202Q00010001000100104Q000100019Q004Q000100013Q00202Q00010001000200104Q000200019Q004Q000100013Q00202Q00010001000300104Q000300019Q004Q000100013Q00202Q00010001000400104Q000400019Q004Q000100013Q00202Q00010001000500104Q000500019Q004Q000100013Q00202Q00010001000600104Q000600019Q004Q000100013Q00202Q00010001000700104Q000700016Q00017Q00023Q00030D3Q0043752Q72656E7443616D657261030B3Q004669656C644F665669657700054Q00F87Q0020295Q00012Q00F8000100013Q0010B1012Q000200012Q0043012Q00017Q00", GetFEnv(), ...);
