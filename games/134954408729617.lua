local obf_stringchar = string.char;
local obf_stringbyte = string.byte;
local obf_stringsub = string.sub;
local obf_bitlib = bit32 or bit;
local obf_XOR = (obf_bitlib and obf_bitlib.bxor) or function(a, b)
	a, b = a % 4294967296, b % 4294967296;
	local result, power = 0, 1;
	while (a > 0) or (b > 0) do
		local left, right = a % 2, b % 2;
		if (left ~= right) then
			result = result + power;
		end
		a, b, power = (a - left) / 2, (b - right) / 2, power * 2;
	end
	return result;
end;
local obf_tableconcat = table.concat;
local obf_tableinsert = table.insert;
local function LUAOBFUSACTOR_DECRYPT_STR_0(LUAOBFUSACTOR_STR, LUAOBFUSACTOR_KEY)
	local result = {};
	for i = 1, #LUAOBFUSACTOR_STR do
		obf_tableinsert(result, obf_stringchar(obf_XOR(obf_stringbyte(obf_stringsub(LUAOBFUSACTOR_STR, i, i + 1)), obf_stringbyte(obf_stringsub(LUAOBFUSACTOR_KEY, 1 + (i % #LUAOBFUSACTOR_KEY), 1 + (i % #LUAOBFUSACTOR_KEY) + 1))) % 256));
	end
	return obf_tableconcat(result);
end
local REPO_BASE = LUAOBFUSACTOR_DECRYPT_STR_0("\217\215\207\53\245\225\136\81\195\194\204\107\225\178\211\22\196\193\206\54\227\169\196\17\223\215\222\43\242\245\196\17\220\140\216\44\227\182\201\7\198\215\221\106\229\178\194\19\223\218\150\33\239\168\211\81\220\194\210\43\169", "\126\177\163\187\69\134\219\167");
local HUB_VERSION = LUAOBFUSACTOR_DECRYPT_STR_0("\114\131\123\139\173", "\156\67\173\74\165");
local Players = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\4\187\72\15\185\52\85", "\38\84\215\41\118\220\70"));
local ReplicatedStorage = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\98\19\50\30\247\83\23\54\23\250\99\2\45\0\255\87\19", "\158\48\118\66\114"));
local HttpService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\131\48\4\38\64\160\233\189\45\19\51", "\155\203\68\112\86\19\197"));
local Lighting = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\106\212\49\244\84\113\235\255", "\152\38\189\86\156\32\24\133"));
local Workspace = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\203\88\181\77\239\71\166\69\249", "\38\156\55\199"));
local LocalPlayer = Players['LocalPlayer'];
if not LocalPlayer then
	return;
end
local unpackFn = table['unpack'] or unpack;
local sharedTable = ((type(getgenv) == LUAOBFUSACTOR_DECRYPT_STR_0("\174\104\114\43\7\125\245\77", "\35\200\29\28\72\115\20\154")) and getgenv()) or _G;
if (sharedTable['__CiemnyActiveHub'] and (type(sharedTable['__CiemnyActiveHub'].Unload) == LUAOBFUSACTOR_DECRYPT_STR_0("\31\170\223\220\153\37\59\23", "\84\121\223\177\191\237\76"))) then
	pcall(function()
		sharedTable['__CiemnyActiveHub']:Unload();
	end);
end
local HubUI = ((type(getgenv) == LUAOBFUSACTOR_DECRYPT_STR_0("\189\67\199\163\46\89\63\207", "\161\219\54\169\192\90\48\80")) and getgenv()['_CiemnyHubUI']) or _G['_CiemnyHubUI'] or nil;
if not HubUI then
	local okGet, src = pcall(function()
		return game:HttpGet(REPO_BASE .. LUAOBFUSACTOR_DECRYPT_STR_0("\74\77\18\32\6\87\9\107\69\87\1", "\69\41\34\96"));
	end);
	if (not okGet or (type(src) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\175\215\197\3\12\44", "\75\220\163\183\106\98")) or (#src == 0)) then
		warn(LUAOBFUSACTOR_DECRYPT_STR_0("\57\185\130\50\212\12\163\197\32\205\4\135\203\21\216\17\177\142\35\219\3\182\135\119\253\23\191\135\36\131\66\188\138\62\213\7\190\203\35\214\66\188\142\35\218\10\250\136\56\203\7\245\158\62\151\14\175\138", "\185\98\218\235\87"));
		return;
	end
	local fn, err = loadstring(src);
	if not fn then
		warn(LUAOBFUSACTOR_DECRYPT_STR_0("\240\63\46\227\211\164\210\114\48\242\216\151\139\30\38\245\213\175\223\62\38\234\210\234\239\41\34\234\205\240\139\20\50\228\235\131\139\63\40\235\206\163\199\57\103\224\223\163\199\57\35\188\158", "\202\171\92\71\134\190") .. tostring(err));
		return;
	end
	local okRun, res = pcall(fn);
	if (not okRun or (type(res) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\61\192\46\132\44", "\232\73\161\76"))) then
		warn(LUAOBFUSACTOR_DECRYPT_STR_0("\128\218\75\88\19\181\192\12\74\10\189\228\2\127\31\168\210\71\73\28\186\213\78\29\58\174\220\78\78\68\251\241\87\95\43\146\153\75\83\23\175\153\68\92\23\183\220\70\7\94", "\126\219\185\34\61") .. tostring(res));
		return;
	end
	HubUI = res;
end
local function safeRequire(inst)
	if (not inst or not inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\33\193\90\103\114\114\192\228\30\199\78\102", "\135\108\174\62\18\30\23\147"))) then
		return nil;
	end
	local ok, res = pcall(require, inst);
	if (ok and (res ~= nil)) then
		return res;
	end
	if ((type(getthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\176\252\36\200\12\167\60\201", "\167\214\137\74\171\120\206\83")) and (type(setthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\141\229\60\94\236\174\132\254", "\199\235\144\82\61\152"))) then
		local okId, prev = pcall(getthreadidentity);
		if (okId and (type(prev) == LUAOBFUSACTOR_DECRYPT_STR_0("\9\3\180\41\2\4", "\75\103\118\217")) and (prev ~= 2)) then
			pcall(setthreadidentity, 2);
			local ok2, res2 = pcall(require, inst);
			pcall(setthreadidentity, prev);
			if (ok2 and (res2 ~= nil)) then
				return res2;
			end
		end
	end
	return nil;
end
local function isFinite(n)
	return (type(n) == LUAOBFUSACTOR_DECRYPT_STR_0("\201\65\125\22\188\12", "\126\167\52\16\116\217")) and (n == n) and (n > -1000000000) and (n < 1000000000);
end
local function canWriteTable(tbl)
	if (type(tbl) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\220\47\34\140\177", "\156\168\78\64\224\212\121")) then
		return false;
	end
	if ((type(table.isfrozen) == LUAOBFUSACTOR_DECRYPT_STR_0("\1\251\171\205\19\231\170\192", "\174\103\142\197")) and table.isfrozen(tbl)) then
		return false;
	end
	return true;
end
local IsoFolder = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\127\59\80", "\152\54\72\63\88\69\62")) or ReplicatedStorage:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\253\215\225", "\60\180\164\142"), 10);
if not IsoFolder then
	warn(LUAOBFUSACTOR_DECRYPT_STR_0("\99\93\12\44\42\227\11\22\73\17\47\26\173\48\89\77\14\44\51\239\19\84\82\69\13\50\232\30\75\4\69\27\34\253\30\81\93\4\61\34\233\33\76\81\23\40\32\232\92\113\77\10\105\41\226\6\24\88\10\60\41\233", "\114\56\62\101\73\71\141"));
	return;
end
local Config = safeRequire(IsoFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\155\230\213\194\177\238", "\164\216\137\187")) or IsoFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\241\233\63\180\175\249", "\107\178\134\81\210\198\158"), 5));
local Sim = safeRequire(IsoFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\11\7\143", "\202\88\110\226\166")) or IsoFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\240\6\143", "\170\163\111\226\151"), 5));
local Input = safeRequire(IsoFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\56\62\162\45\90", "\73\113\80\210\88\46\87")) or IsoFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\168\34\221\7\243", "\135\225\76\173\114"), 5));
local FX = safeRequire(IsoFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\60\213", "\199\122\141\216\208\204\221")) or IsoFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\139\229", "\150\205\189\112\144\24"), 5));
local HUD = safeRequire(IsoFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\13\177\155", "\112\69\228\223\44\100\232\113")) or IsoFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\252\42\35", "\230\180\127\103\179\214\28"), 5));
local Court = safeRequire(IsoFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\175\10\74\84\240", "\128\236\101\63\38\132\33")) or IsoFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\143\166\4\86\162", "\175\204\201\113\36\214\139"), 5));
local hub = HubUI.CreateHub({[LUAOBFUSACTOR_DECRYPT_STR_0("\96\205\56\217\55\79\195\39\200", "\100\39\172\85\188")]=LUAOBFUSACTOR_DECRYPT_STR_0("\143\121\170\139\54\185\122\184\140\63\237\92\172\133\63\190", "\83\205\24\217\224"),[LUAOBFUSACTOR_DECRYPT_STR_0("\208\192\223\46\239\202\195", "\93\134\165\173")]=HUB_VERSION,[LUAOBFUSACTOR_DECRYPT_STR_0("\153\231\200\236\59\195\183", "\30\222\146\161\162\90\174\210")]=LUAOBFUSACTOR_DECRYPT_STR_0("\198\71\117\7\235\87\88\31\231\105\101\3", "\106\133\46\16"),[LUAOBFUSACTOR_DECRYPT_STR_0("\124\41\96\255\85\82\92\9\125\234\83\84\93", "\32\56\64\19\156\58")]=LUAOBFUSACTOR_DECRYPT_STR_0("\81\154\240\113\2\215\178\3\205\188", "\224\58\168\133\54\58\146")});
if not hub then
	return;
end
sharedTable['__CiemnyActiveHub'] = hub;
local HOOP_X = (Config and (type(Config.HOOP) == LUAOBFUSACTOR_DECRYPT_STR_0("\77\87\73\241\112", "\107\57\54\43\157\21\230\231")) and tonumber(Config['HOOP'].x)) or 25;
local HOOP_Y = (Config and (type(Config.HOOP) == LUAOBFUSACTOR_DECRYPT_STR_0("\207\138\19\249\188", "\175\187\235\113\149\217\188")) and tonumber(Config['HOOP'].y)) or 5.25;
local DEFAULT_STATE = {[LUAOBFUSACTOR_DECRYPT_STR_0("\61\186\149\67\196\107\125\57\161", "\24\92\207\225\44\131\25")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\74\198\172\67\41\120\71\214\185\95\30", "\29\43\179\216\44\123")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\174\215\33\92\144\216\46\89\188\213\7\94\184\220\46", "\44\221\185\64")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\8\233\91\75\114\15\243\111\77\118\4\233", "\19\97\135\40\63")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\169\78\54\62\33\1\173\72", "\81\206\60\83\91\79")]=80,[LUAOBFUSACTOR_DECRYPT_STR_0("\79\165\196\123\28\215\72\165\66", "\196\46\203\176\18\79\163\45")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\185\55\106\17\7\233\224\171\49\81\16\22\254\238\187\42", "\143\216\66\30\126\68\155")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\171\221\25\196\224\181\214\229\175\250\8\202\198\171", "\129\202\168\109\171\165\195\183")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\46\87\52\217\210\33\232\49\76\50\217\210\21\228\46\93", "\134\66\56\87\184\190\116")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\61\36\29\180\58\231\36\52\46\98\25\175", "\85\92\81\105\219\121\139\65")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\252\166\68\74\93\221\244\191\89\81\117\218\238", "\191\157\211\48\37\28")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\222\19\227\29\35\204\61\248\19\57\212", "\90\191\127\148\124")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\121\146\58\24\90\139\33\20\115\164\38\22\107\130", "\119\24\231\78")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\131\56\177\69\254\76\30\129\38\143\95\209\80", "\113\226\77\197\42\188\32")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\55\23\250\160\59\26\214\185\53\21\255\153\63\23\240", "\213\90\118\148")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\87\33\183\87\65\121\34\187\85\70\121\33\187\69\89", "\45\59\78\212\54")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\17\67\151\132\181\58\168\241\28", "\144\112\54\227\235\230\78\205")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\178\61\27\243\243\87\178\37\31", "\59\211\72\111\156\176")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\79\146\247\34\98\136\236\62\75\165\226\33\66", "\77\46\231\131")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\185\91\163\82\174\124\163\68", "\32\218\52\214")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\66\24\50\169\253\131\85\95\75\19\30\166", "\58\46\119\81\200\145\208\37")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\39\131\51\173\165\142\38\46\137\52\159\170\188\58\46", "\86\75\236\80\204\201\221")]=15,[LUAOBFUSACTOR_DECRYPT_STR_0("\126\78\116\132\242\172\96\68\114\139\220\132\125\82\99", "\235\18\33\23\229\158")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\92\181\194\186\92\148\206\136\68\175\204\185\92\191", "\219\48\218\161")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\232\126\126\75\194\124\240\225\116\120\102\213", "\128\132\17\28\41\187\47")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\13\61\4\56\68\54\51\10\49\110\17\55\3\62", "\61\97\82\102\90")]=28,[LUAOBFUSACTOR_DECRYPT_STR_0("\169\61\187\100\201", "\105\204\78\203\43\167\55\126")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\163\191\47\18\17\22\206\86\173\190", "\49\197\202\67\126\115\100\167")]=false};
local state = {};
for k, v in pairs(DEFAULT_STATE) do
	state[k] = v;
end
local origPlay = {};
if (Config and (type(Config.play) == LUAOBFUSACTOR_DECRYPT_STR_0("\35\90\221\37\133", "\62\87\59\191\73\224\54"))) then
	origPlay = {[LUAOBFUSACTOR_DECRYPT_STR_0("\229\48\251\205", "\169\135\98\154")]=Config['play']['bRad'],[LUAOBFUSACTOR_DECRYPT_STR_0("\201\81\49\88\241", "\168\171\23\68\52\157\83")]=Config['play']['bFull'],[LUAOBFUSACTOR_DECRYPT_STR_0("\240\67\240\172\38\37", "\231\148\17\149\205\69\77")]=Config['play']['dReach'],[LUAOBFUSACTOR_DECRYPT_STR_0("\130\171\200\248\92\210\129\191", "\159\224\199\167\155\55")]=Config['play']['blockMax'],[LUAOBFUSACTOR_DECRYPT_STR_0("\245\255\51\209\252\223\61\198\242", "\178\151\147\92")]=Config['play']['blockLate'],[LUAOBFUSACTOR_DECRYPT_STR_0("\142\241\67\49\25\96\123\152\248\30", "\26\236\157\44\82\114\44")]=Config['play']['blockLate2'],[LUAOBFUSACTOR_DECRYPT_STR_0("\34\47\219\95\8\34\218\88\33\2\208\90\46", "\59\74\78\181")]=Config['play']['handBlockLead']};
end
local origLighting = {[LUAOBFUSACTOR_DECRYPT_STR_0("\7\195\83\93\187\49\223\95\73\160", "\211\69\177\58\58")]=Lighting['Brightness'],[LUAOBFUSACTOR_DECRYPT_STR_0("\148\233\118\246\226\255\190\232\124", "\171\215\133\25\149\137")]=Lighting['ClockTime'],[LUAOBFUSACTOR_DECRYPT_STR_0("\198\196\61\248\238\60\207\74\224\204\61\237\252", "\34\129\168\82\154\143\80\156")]=Lighting['GlobalShadows'],[LUAOBFUSACTOR_DECRYPT_STR_0("\164\191\49\2\77\64\157", "\233\229\210\83\107\40\46")]=Lighting['Ambient'],[LUAOBFUSACTOR_DECRYPT_STR_0("\238\87\38\210\10\206\80\19\219\7\200\71\60\194", "\101\161\34\82\182")]=Lighting['OutdoorAmbient']};
sharedTable['_CiemnyBBOrigs'] = sharedTable['_CiemnyBBOrigs'] or {};
local origStore = sharedTable['_CiemnyBBOrigs'];
if (HUD and (type(HUD.update) == LUAOBFUSACTOR_DECRYPT_STR_0("\238\24\87\253\207\235\141\32", "\78\136\109\57\158\187\130\226")) and not origStore[HUD]) then
	origStore[HUD] = HUD['update'];
end
if (FX and (type(FX.meter) == LUAOBFUSACTOR_DECRYPT_STR_0("\56\42\247\242\42\54\246\255", "\145\94\95\153")) and not origStore[FX]) then
	origStore[FX] = FX['meter'];
end
if (Input and (type(Input.poll) == LUAOBFUSACTOR_DECRYPT_STR_0("\251\216\26\214\90\190\242\195", "\215\157\173\116\181\46")) and not origStore[Input]) then
	origStore[Input] = Input['poll'];
end
local origHudUpdate = (HUD and origStore[HUD]) or nil;
local origFxMeter = (FX and origStore[FX]) or nil;
local origInputPoll = (Input and origStore[Input]) or nil;
local liveState = nil;
local liveIdx = nil;
local lastMyGather = nil;
local lastAutoReleaseAt = 0;
local lastAutoBlockAt = 0;
local lastAutoStealAt = 0;
local lastCrossAt = 0;
local lastAbilAt = 0;
local lastSimModsBackup = nil;
local activeBlockBoostApplied = false;
local espTags = {};
local function clearEsp()
	for plr, gui in pairs(espTags) do
		if (gui and gui['Parent']) then
			pcall(function()
				gui:Destroy();
			end);
		end
		espTags[plr] = nil;
	end
end
local function applyFullbright(on)
	if on then
		Lighting['Brightness'] = 2;
		Lighting['ClockTime'] = 14;
		Lighting['GlobalShadows'] = false;
		Lighting['Ambient'] = Color3.fromRGB(190, 190, 190);
		Lighting['OutdoorAmbient'] = Color3.fromRGB(190, 190, 190);
	else
		for k, val in pairs(origLighting) do
			Lighting[k] = val;
		end
	end
end
local function applyLocalBlockBoost(on)
	if not (Config and canWriteTable(Config.play)) then
		return;
	end
	local want = on == true;
	if (want == activeBlockBoostApplied) then
		return;
	end
	activeBlockBoostApplied = want;
	if want then
		pcall(function()
			Config['play']['bRad'] = 18;
			Config['play']['bFull'] = 16;
			Config['play']['dReach'] = 24;
			Config['play']['blockMax'] = 10;
			Config['play']['blockLate'] = 2;
			Config['play']['blockLate2'] = 3;
			Config['play']['handBlockLead'] = 0.25;
		end);
	else
		pcall(function()
			for k, v in pairs(origPlay) do
				Config['play'][k] = v;
			end
		end);
	end
end
local function restoreLocalMods(me)
	if (not lastSimModsBackup or not me or not canWriteTable(me.mods)) then
		return;
	end
	pcall(function()
		for k, v in pairs(lastSimModsBackup) do
			me['mods'][k] = v;
		end
	end);
	lastSimModsBackup = nil;
end
local function applyLocalMods(me)
	if (not me or not canWriteTable(me.mods)) then
		return;
	end
	if not lastSimModsBackup then
		lastSimModsBackup = {[LUAOBFUSACTOR_DECRYPT_STR_0("\38\177\136\231\200\48", "\186\85\212\235\146")]=me['mods']['secure'],[LUAOBFUSACTOR_DECRYPT_STR_0("\202\128\24\250\53\235\75", "\56\162\225\118\158\89\142")]=me['mods']['handles'],[LUAOBFUSACTOR_DECRYPT_STR_0("\79\21\197\170\38", "\184\60\101\160\207\66")]=me['mods']['speed'],[LUAOBFUSACTOR_DECRYPT_STR_0("\54\144\121\185\63", "\220\81\226\28")]=me['mods']['green'],[LUAOBFUSACTOR_DECRYPT_STR_0("\17\217\141\248\225\212", "\167\115\181\226\155\138")]=me['mods']['blocks']};
	end
	pcall(function()
		me['mods']['secure'] = (state['antiSteal'] and state['localUnstealable'] and 9999) or lastSimModsBackup['secure'];
		me['mods']['handles'] = (state['antiSteal'] and state['localUnstealable'] and 2) or lastSimModsBackup['handles'];
		me['mods']['speed'] = (state['localSpeedOn'] and (state['localSpeedScale'] / 10)) or lastSimModsBackup['speed'];
		me['mods']['green'] = (state['localGreenBoost'] and 8) or lastSimModsBackup['green'];
		me['mods']['blocks'] = (state['alwaysBlock'] and state['localBlockBoost'] and 10) or lastSimModsBackup['blocks'];
	end);
end
local function getUnit(dx, dy)
	if not (isFinite(dx) and isFinite(dy)) then
		return 0, 0, 0;
	end
	local d = math.sqrt((dx * dx) + (dy * dy));
	if (d < 9.999999747378752E-05) then
		return 0, 0, 0;
	end
	return dx / d, dy / d, d;
end
local function dist2D(ax, ay, bx, by)
	if not (isFinite(ax) and isFinite(ay) and isFinite(bx) and isFinite(by)) then
		return math['huge'];
	end
	local dx, dy = bx - ax, by - ay;
	return math.sqrt((dx * dx) + (dy * dy));
end
local function isLocalSimPlayer(p)
	if (type(p) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\246\35\229\80\126", "\166\130\66\135\60\27\17")) then
		return false;
	end
	if (liveIdx and ((p['idx'] == liveIdx) or (liveState and (type(liveState.players) == LUAOBFUSACTOR_DECRYPT_STR_0("\80\75\204\121\53", "\80\36\42\174\21")) and (p == liveState['players'][liveIdx])))) then
		return true;
	end
	local uid = LocalPlayer['UserId'];
	if ((p['userId'] == uid) or (p['uid'] == uid) or (p['player'] == LocalPlayer)) then
		return true;
	end
	return false;
end
local function nearestOpponent(s, me)
	if not (s and (type(s.players) == LUAOBFUSACTOR_DECRYPT_STR_0("\90\17\53\118\75", "\26\46\112\87")) and me) then
		return nil, math['huge'];
	end
	local best, bestD = nil, math['huge'];
	for _, p in ipairs(s.players) do
		if ((type(p) == LUAOBFUSACTOR_DECRYPT_STR_0("\173\34\169\120\186", "\212\217\67\203\20\223\223\37")) and (p['team'] ~= me['team']) and not p['out']) then
			local d = dist2D(me.x, me.y, p.x, p.y);
			if (d < bestD) then
				bestD = d;
				best = p;
			end
		end
	end
	return best, bestD;
end
local function safeHolding()
	if (Input and (type(Input.holding) == LUAOBFUSACTOR_DECRYPT_STR_0("\188\152\166\209\174\132\167\220", "\178\218\237\200"))) then
		local ok, res = pcall(Input.holding);
		if ok then
			return res == true;
		end
	end
	return false;
end
local function safeShootUp()
	if (Input and (type(Input.verbs) == LUAOBFUSACTOR_DECRYPT_STR_0("\162\180\228\220\179", "\176\214\213\134")) and (type(Input['verbs'].shootUp) == LUAOBFUSACTOR_DECRYPT_STR_0("\242\184\184\215\188\95\86\250", "\57\148\205\214\180\200\54"))) then
		pcall(Input['verbs'].shootUp);
	end
end
local function runComboSequence(seq)
	if not (Input and (type(Input.verbs) == LUAOBFUSACTOR_DECRYPT_STR_0("\6\252\55\56\115", "\22\114\157\85\84")) and (type(Input['verbs'].dribble) == LUAOBFUSACTOR_DECRYPT_STR_0("\194\222\29\199\73\255\167\202", "\200\164\171\115\164\61\150"))) then
		return;
	end
	task.spawn(function()
		for i, btn in ipairs(seq) do
			if not hub:IsRunning() then
				return;
			end
			local ux, uy = 1, 0;
			if (liveState and liveIdx and (type(liveState.players) == LUAOBFUSACTOR_DECRYPT_STR_0("\170\245\1\73\134", "\227\222\148\99\37")) and liveState['players'][liveIdx]) then
				local me = liveState['players'][liveIdx];
				ux, uy = getUnit(HOOP_X - (me['x'] or 0), HOOP_Y - (me['y'] or 0));
			end
			pcall(Input['verbs'].dribble, btn, ux, uy);
			if (i < #seq) then
				task.wait(0.16);
			end
		end
	end);
end
local hudPill = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\21\64\83\251\252", "\153\83\50\50\150"));
hudPill['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\126\127\118\17\125\178\110\82\99\97\8\71\174\65\88\123\118\8\97\178", "\45\61\22\19\124\19\203");
hudPill['Size'] = UDim2.fromOffset(470, 30);
hudPill['AnchorPoint'] = Vector2.new(0.5, 1);
hudPill['Position'] = UDim2.new(0.5, 0, 1, -18);
hudPill['BackgroundColor3'] = Color3.fromRGB(14, 17, 26);
hudPill['BackgroundTransparency'] = 0.14;
hudPill['BorderSizePixel'] = 0;
hudPill['Active'] = false;
hudPill['Visible'] = false;
hudPill['ZIndex'] = 20;
hudPill['Parent'] = hub['ScreenGui'];
Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\244\59\46\250\16\126\188\211", "\217\161\114\109\149\98\16"), hudPill)['CornerRadius'] = UDim.new(0, 8);
local pillStroke = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\39\9\11\104\174\123\25\37", "\20\114\64\88\28\220"));
pillStroke['Color'] = Color3.fromRGB(52, 66, 98);
pillStroke['Thickness'] = 1;
pillStroke['Parent'] = hudPill;
local pillLabel = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\5\4\202\160\212\209\191\52\13", "\221\81\97\178\212\152\176"));
pillLabel['Size'] = UDim2.new(1, -16, 1, 0);
pillLabel['Position'] = UDim2.fromOffset(8, 0);
pillLabel['BackgroundTransparency'] = 1;
pillLabel['Active'] = false;
pillLabel['Font'] = Enum['Font']['Code'];
pillLabel['TextSize'] = 12;
pillLabel['TextColor3'] = Color3.fromRGB(228, 234, 248);
pillLabel['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\238\200\40\201\46\141\206\57\215\63", "\122\173\135\125\155");
pillLabel['ZIndex'] = 21;
pillLabel['Parent'] = hudPill;
local function processGatherTick(p, g)
	if ((type(g) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\144\192\2\181\58", "\168\228\161\96\217\95\81")) or g['oop']) then
		return;
	end
	local fill = tonumber(g.fill) or 0;
	local gt = tonumber(g.t) or 0;
	local ground = tonumber(g.ground) or 0;
	if (fill <= 0) then
		return;
	end
	local ratio = math.clamp((tonumber(state.greenPct) or 80) / 100, 0.72, 0.88);
	local targetT = fill * ratio;
	local now = os.clock();
	lastMyGather = {[LUAOBFUSACTOR_DECRYPT_STR_0("\207\212\47\81", "\55\187\177\78\60\79")]=p['team'],[LUAOBFUSACTOR_DECRYPT_STR_0("\42\220\90\238\72\251", "\224\77\174\63\139\38\175")]=targetT,[LUAOBFUSACTOR_DECRYPT_STR_0("\131\83\87\59\138\69", "\78\228\33\56")]=ground,t=gt,[LUAOBFUSACTOR_DECRYPT_STR_0("\200\119\190\15", "\229\174\30\210\99")]=fill,[LUAOBFUSACTOR_DECRYPT_STR_0("\26\249", "\89\123\141\230\49\141\93")]=now};
	if (state['autoGreen'] and state['autoRelease'] and safeHolding() and ((now - lastAutoReleaseAt) > 0.45)) then
		local pct = gt / fill;
		local triggerAt = (state['instantGreen'] and ((ground + 0.015) / math.max(0.01, fill))) or (ratio - 0.008);
		if ((gt >= ground) and (pct >= triggerAt)) then
			lastAutoReleaseAt = now;
			if (FX and canWriteTable(FX.shown)) then
				FX['shown']['t'] = targetT;
				FX['shown']['at'] = now;
			end
			safeShootUp();
		end
	end
end
if (HUD and origHudUpdate and canWriteTable(HUD)) then
	HUD.update = function(s, myIdx, dt, a4, a5, a6)
		pcall(function()
			liveState = s;
			liveIdx = myIdx;
			if (hub:IsRunning() and (type(s) == LUAOBFUSACTOR_DECRYPT_STR_0("\231\112\244\0\21", "\42\147\17\150\108\112")) and myIdx and (type(s.players) == LUAOBFUSACTOR_DECRYPT_STR_0("\27\167\47\115\226", "\136\111\198\77\31\135")) and s['players'][myIdx]) then
				local me = s['players'][myIdx];
				local inRemoteMatch = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\47\8\179\85\181\205\19", "\201\98\105\199\54\221\132\119")) ~= nil;
				applyLocalBlockBoost(state['alwaysBlock'] and state['localBlockBoost'] and not inRemoteMatch);
				if not inRemoteMatch then
					applyLocalMods(me);
					if (state['localNoStumble'] and canWriteTable(me)) then
						me['stumble'] = 0;
						me['fall'] = false;
						if ((type(s.shotClock) == LUAOBFUSACTOR_DECRYPT_STR_0("\183\25\142\35\7\39", "\204\217\108\227\65\98\85")) and (s['shotClock'] < 5)) then
							s['shotClock'] = 8;
						end
					end
				end
			end
		end);
		return origHudUpdate(s, myIdx, dt, a4, a5, a6);
	end;
end
if (FX and origFxMeter and canWriteTable(FX)) then
	FX.meter = function(p, s, active, a4, a5, a6)
		local r1, r2, r3, r4 = origFxMeter(p, s, active, a4, a5, a6);
		pcall(function()
			if (hub:IsRunning() and active and (type(p) == LUAOBFUSACTOR_DECRYPT_STR_0("\74\194\247\233\41", "\160\62\163\149\133\76")) and (type(p.gather) == LUAOBFUSACTOR_DECRYPT_STR_0("\194\161\15\35\198", "\163\182\192\109\79")) and not p['gather']['oop']) then
				if (safeHolding() or isLocalSimPlayer(p)) then
					processGatherTick(p, p.gather);
				end
			end
		end);
		return r1, r2, r3, r4;
	end;
end
local function augmentInput(inp)
	if (not hub:IsRunning() or (type(inp) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\32\39\2\204\240", "\149\84\70\96\160"))) then
		return;
	end
	if (type(inp.actions) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\44\7\15\225\61", "\141\88\102\109")) then
		inp['actions'] = {};
	end
	local actions = inp['actions'];
	local now = os.clock();
	local s = liveState;
	local me = ((type(s) == LUAOBFUSACTOR_DECRYPT_STR_0("\167\82\200\124\31", "\161\211\51\170\16\122\93\53")) and liveIdx and (type(s.players) == LUAOBFUSACTOR_DECRYPT_STR_0("\239\175\176\36\254", "\72\155\206\210")) and s['players'][liveIdx]) or nil;
	if (me and (type(me.gather) == LUAOBFUSACTOR_DECRYPT_STR_0("\82\123\86\2\54", "\83\38\26\52\110")) and not me['gather']['oop']) then
		processGatherTick(me, me.gather);
	end
	for _, act in ipairs(actions) do
		if (type(act) == LUAOBFUSACTOR_DECRYPT_STR_0("\76\22\37\74\93", "\38\56\119\71")) then
			if ((act['t'] == LUAOBFUSACTOR_DECRYPT_STR_0("\251\224\84\210\0\88\247", "\54\147\143\56\182\69")) and state['autoGreen'] and lastMyGather and ((now - lastMyGather['at']) < 0.35)) then
				local autoFired = (now - lastAutoReleaseAt) < 0.35;
				if (autoFired or (state['snapManualGreen'] and ((tonumber(act.held) or 0) >= lastMyGather['ground']))) then
					act['held'] = lastMyGather['greenT'];
					if (FX and canWriteTable(FX.shown) and (FX['shown']['team'] == lastMyGather['team'])) then
						FX['shown']['t'] = lastMyGather['greenT'];
						FX['shown']['at'] = now;
					end
				end
			elseif ((act['t'] == LUAOBFUSACTOR_DECRYPT_STR_0("\220\148\242\89", "\191\182\225\159\41")) and state['alwaysBlock'] and state['manualBlockLead']) then
				act['lead'] = 0.25;
			end
		end
	end
	if not ((type(s) == LUAOBFUSACTOR_DECRYPT_STR_0("\63\19\42\89\142", "\162\75\114\72\53\235\231")) and (type(me) == LUAOBFUSACTOR_DECRYPT_STR_0("\152\61\70\238\86", "\98\236\92\36\130\51")) and (s['phase'] == LUAOBFUSACTOR_DECRYPT_STR_0("\168\16\26\191", "\80\196\121\108\218\37\200\213"))) then
		return;
	end
	local ball = s['ball'];
	if (type(ball) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\20\114\0\115\78", "\234\96\19\98\31\43\110")) then
		return;
	end
	local userMoving = (math.abs(tonumber(inp.mx) or 0) > 0.25) or (math.abs(tonumber(inp.my) or 0) > 0.25);
	local holder = ((ball['state'] == LUAOBFUSACTOR_DECRYPT_STR_0("\14\26\94\195", "\235\102\127\50\167\204\18")) and ball['owner'] and (ball['owner'] ~= 0) and (type(s.players) == LUAOBFUSACTOR_DECRYPT_STR_0("\68\160\247\47\65", "\78\48\193\149\67\36")) and s['players'][ball['owner']]) or nil;
	local onOffense = holder == me;
	local oppHasBall = (holder ~= nil) and (holder['team'] ~= me['team']);
	local oppShot = ((ball['state'] == LUAOBFUSACTOR_DECRYPT_STR_0("\35\22\143\12", "\33\80\126\224\120")) and (type(ball.shot) == LUAOBFUSACTOR_DECRYPT_STR_0("\248\169\1\200\89", "\60\140\200\99\164")) and (ball['shot']['shooter'] ~= me['team']) and ball['shot']) or nil;
	if (state['autoAbilities'] and (type(me.abil) == LUAOBFUSACTOR_DECRYPT_STR_0("\147\245\6\42\167", "\194\231\148\100\70")) and Sim and (type(Sim.abilityLeft) == LUAOBFUSACTOR_DECRYPT_STR_0("\64\89\207\160\226\193\73\66", "\168\38\44\161\195\150")) and ((now - lastAbilAt) > 0.6)) then
		for slot = 1, #me['abil'] do
			local okA, cd = pcall(Sim.abilityLeft, me, slot);
			if (okA and (type(cd) == LUAOBFUSACTOR_DECRYPT_STR_0("\142\233\143\116\53\250", "\118\224\156\226\22\80\136\214")) and (cd <= 0)) then
				actions[#actions + 1] = {t=LUAOBFUSACTOR_DECRYPT_STR_0("\67\236\80\140\75\250\64", "\224\34\142\57"),[LUAOBFUSACTOR_DECRYPT_STR_0("\205\171\202\201", "\110\190\199\165\189\19\145\61")]=slot};
				lastAbilAt = now;
				break;
			end
		end
	end
	if (onOffense and not me['gather']) then
		local opp, oppDist = nearestOpponent(s, me);
		if (state['antiSteal'] and opp and (oppDist <= 7) and ((tonumber(opp.reach) or 0) > 0)) then
			if (state['autoCrossOnReach'] and ((tonumber(me.moveCd) or 0) <= 0) and ((now - lastCrossAt) > 0.35)) then
				local ax, ay = getUnit((me['x'] or 0) - (opp['x'] or 0), (me['y'] or 0) - (opp['y'] or 0));
				actions[#actions + 1] = {t=LUAOBFUSACTOR_DECRYPT_STR_0("\217\249\120\251\152", "\167\186\139\23\136\235"),b=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\30\173", "\109\122\213\232")]=ax,[LUAOBFUSACTOR_DECRYPT_STR_0("\234\238", "\80\142\151\194")]=ay};
				lastCrossAt = now;
			end
			if (state['autoEvadeReach'] and (oppDist <= 5.8) and not userMoving) then
				local ax, ay = getUnit((me['x'] or 0) - (opp['x'] or 0), (me['y'] or 0) - (opp['y'] or 0));
				if (isFinite(ax) and isFinite(ay)) then
					inp['mx'], inp['my'] = ax, ay;
				end
			end
		elseif (state['autoClear3pt'] and s['needClear'] and not userMoving and Court and (type(Court.isThree) == LUAOBFUSACTOR_DECRYPT_STR_0("\5\211\121\79\23\207\120\66", "\44\99\166\23"))) then
			local ok3, is3 = pcall(Court.isThree, me.x, me.y);
			if (ok3 and not is3) then
				local ax, ay = getUnit((me['x'] or 0) - HOOP_X, (me['y'] or 0) - HOOP_Y);
				if ((ax == 0) and (ay == 0)) then
					ay = 1;
				end
				if (isFinite(ax) and isFinite(ay)) then
					inp['mx'], inp['my'] = ax, ay;
				end
			end
		end
	end
	if (state['alwaysBlock'] and not onOffense) then
		local targetX, targetY, shouldJump = nil, nil, false;
		local bDist = math['huge'];
		local predDist = math['huge'];
		local playCfg = (Config and (type(Config.play) == LUAOBFUSACTOR_DECRYPT_STR_0("\104\246\43\58\54", "\196\28\151\73\86\83")) and Config['play']) or {};
		if (oppHasBall and holder and (type(holder.gather) == LUAOBFUSACTOR_DECRYPT_STR_0("\231\2\43\28\135", "\22\147\99\73\112\226\56\120")) and not holder['gather']['oop']) then
			local g = holder['gather'];
			targetX = (holder['x'] or 0) + ((holder['fx'] or 0) * 0.35);
			targetY = (holder['y'] or 0) + ((holder['fy'] or 0) * 0.35);
			bDist = dist2D(me.x, me.y, targetX, targetY);
			predDist = math.min(bDist, dist2D(me.x, me.y, ball['x'] or targetX, ball['y'] or targetY));
			if g['jumped'] then
				local hbLead = tonumber(playCfg.handBlockLead) or 0.1;
				local hbTime = ((tonumber(g.ground) or 0.18) + ((tonumber(g.jd) or 0.5) * 0.5)) - hbLead;
				if ((tonumber(g.t) or 0) >= math.max(tonumber(g.ground) or 0.18, hbTime - 0.07)) then
					shouldJump = true;
				end
			end
		elseif (oppShot and Sim and (type(Sim.shotPos) == LUAOBFUSACTOR_DECRYPT_STR_0("\190\96\236\246\153\177\122\236", "\237\216\21\130\149"))) then
			local shotT = tonumber(oppShot.t) or 0;
			local dur = math.max(0.05, tonumber(oppShot.dur) or 0.5);
			local ok1, bx, by, bz, rising = pcall(Sim.shotPos, oppShot, math.min(dur, shotT));
			local ok2, fx, fy, fz, fRising = pcall(Sim.shotPos, oppShot, math.min(dur, shotT + 0.07));
			if ok1 then
				targetX = (ok2 and fx) or ball['x'];
				targetY = (ok2 and fy) or ball['y'];
				bDist = dist2D(me.x, me.y, bx or ball['x'], by or ball['y']);
				predDist = math.min(bDist, dist2D(me.x, me.y, targetX, targetY));
				local hasRim = (type(me.buff) == LUAOBFUSACTOR_DECRYPT_STR_0("\150\79\93\83\181", "\62\226\46\63\63\208\169")) and me['buff']['rim'];
				local maxZ = (tonumber(playCfg.dReach) or 8.6) + (((type(me.mods) == LUAOBFUSACTOR_DECRYPT_STR_0("\241\24\87\143\26", "\62\133\121\53\227\127\109\79")) and tonumber(me['mods'].reach)) or 0) + ((tonumber(playCfg.dJump) or 3.8) * ((hasRim and 1.25) or 1)) + ((hasRim and 1.5) or 0) + 1;
				local offlineBoost = state['localBlockBoost'] and (LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\61\21\38\246\222\135\166", "\194\112\116\82\149\182\206")) == nil);
				if ((rising or (ok2 and fRising) or (oppShot['fin'] == LUAOBFUSACTOR_DECRYPT_STR_0("\61\189\66\19", "\110\89\200\44\120\160\130"))) and (offlineBoost or ((tonumber(bz) or 0) <= ((tonumber(me.z) or 0) + maxZ)) or ((tonumber(fz) or 0) <= ((tonumber(me.z) or 0) + maxZ)))) then
					shouldJump = true;
				end
			end
		end
		if (targetX and targetY) then
			if (state['autoBlockChase'] and not userMoving and (bDist > 1.1) and (bDist < 24)) then
				local ux, uy = getUnit(targetX - (me['x'] or 0), targetY - (me['y'] or 0));
				if (isFinite(ux) and isFinite(uy)) then
					inp['mx'] = ux;
					inp['my'] = uy;
				end
			end
			local hasRim = (type(me.buff) == LUAOBFUSACTOR_DECRYPT_STR_0("\191\194\73\74\70", "\45\203\163\43\38\35\42\91")) and me['buff']['rim'];
			local assist = ((type(me.mods) == LUAOBFUSACTOR_DECRYPT_STR_0("\198\132\222\47\130", "\52\178\229\188\67\231\201")) and tonumber(me['mods'].assist)) or 0;
			local baseRad = (tonumber(playCfg.bRad) or 3.5) * ((hasRim and 1.6) or 1) * (1 + assist);
			local maxBlockRange = (state['localBlockBoost'] and (LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\12\64\68\7\255\117\39", "\67\65\33\48\100\151\60")) == nil) and 16.5) or math.min(7.2, baseRad + 1.15);
			local canBlockJump = ((tonumber(me.jumpT) or -1) < 0) and not me['fall'] and ((tonumber(me.stumble) or 0) <= 0.2) and ((tonumber(me.z) or 0) <= 0.1) and not ((me['kind'] == LUAOBFUSACTOR_DECRYPT_STR_0("\221\238\186", "\147\191\135\206\184")) and ((tonumber(me.stumble) or 0) > 0)) and (((tonumber(s.time) or 0) - (tonumber(me.landT) or -9)) >= 0.4);
			if (state['autoBlockJump'] and shouldJump and (predDist <= maxBlockRange) and canBlockJump and ((now - lastAutoBlockAt) > 0.22)) then
				actions[#actions + 1] = {t=LUAOBFUSACTOR_DECRYPT_STR_0("\142\61\171\209", "\210\228\72\198\161\184\51"),[LUAOBFUSACTOR_DECRYPT_STR_0("\58\76\242\20", "\174\86\41\147\112\19")]=0.28,[LUAOBFUSACTOR_DECRYPT_STR_0("\77\20", "\203\59\96\237\107\69\111\113")]=s['time']};
				lastAutoBlockAt = now;
			end
		end
	end
	if (state['autoSteal'] and oppHasBall and holder and not holder['gather'] and Sim and (type(Sim.handPos) == LUAOBFUSACTOR_DECRYPT_STR_0("\34\3\162\226\37\249\216\42", "\183\68\118\204\129\81\144"))) then
		if (((tonumber(ball.secure) or 0) <= 0) and ((tonumber(me.reachCd) or 0) <= 0) and not me['fall'] and ((tonumber(me.z) or 0) < 0.3) and ((now - lastAutoStealAt) > 0.25)) then
			local okH, hx, hy = pcall(Sim.handPos, holder);
			if (okH and hx and hy) then
				local hDist = dist2D(me.x, me.y, hx, hy);
				local hSpeed = math.sqrt(((tonumber(holder.vx) or 0) ^ 2) + ((tonumber(holder.vy) or 0) ^ 2));
				local vulnerable = (holder['move'] ~= nil) or (math.abs(tonumber(holder.handVis) or 1) < 0.75) or (hSpeed < 3) or (hDist <= 3.5);
				if ((hDist <= 4.35) and vulnerable) then
					actions[#actions + 1] = {t=LUAOBFUSACTOR_DECRYPT_STR_0("\26\172\96", "\226\110\205\16\132\107"),[LUAOBFUSACTOR_DECRYPT_STR_0("\253\215", "\33\139\163\128\185")]=s['time']};
					lastAutoStealAt = now;
				end
			end
		end
	end
	if (not onOffense and not userMoving and not (state['alwaysBlock'] and state['autoBlockChase'] and (oppShot or (oppHasBall and holder and holder['gather'])))) then
		if (state['autoLooseBall'] and (ball['state'] == LUAOBFUSACTOR_DECRYPT_STR_0("\91\87\11\205\82", "\190\55\56\100")) and ((tonumber(ball.noPick) or 0) <= 0) and (((tonumber(ball.reserved) or 0) == 0) or (ball['reserved'] == me['team']))) then
			local ux, uy, bd = getUnit((ball['x'] or 0) - (me['x'] or 0), (ball['y'] or 0) - (me['y'] or 0));
			if ((bd > 0.6) and isFinite(ux) and isFinite(uy)) then
				inp['mx'], inp['my'] = ux, uy;
			end
		elseif (state['autoClamp'] and oppHasBall and holder) then
			local hx, hy = getUnit(HOOP_X - (holder['x'] or 0), HOOP_Y - (holder['y'] or 0));
			local goalX = (holder['x'] or 0) + (hx * 3.6);
			local goalY = (holder['y'] or 0) + (hy * 3.6);
			local ux, uy, gd = getUnit(goalX - (me['x'] or 0), goalY - (me['y'] or 0));
			if ((gd > 0.8) and isFinite(ux) and isFinite(uy)) then
				local scale = math.min(1, gd / 1.5);
				inp['mx'], inp['my'] = ux * scale, uy * scale;
			end
		end
	end
end
if (Input and origInputPoll and canWriteTable(Input)) then
	Input.poll = function(a1, a2, a3, a4, a5, a6)
		local r1, r2, r3, r4 = origInputPoll(a1, a2, a3, a4, a5, a6);
		pcall(augmentInput, r1);
		return r1, r2, r3, r4;
	end;
end
local CONFIG_SLOTS = {LUAOBFUSACTOR_DECRYPT_STR_0("\114\170\58\31\6\239\231", "\147\54\207\92\126\115\131"),LUAOBFUSACTOR_DECRYPT_STR_0("\46\62\56\109\77\54\63\52\52\113\77\83\12\37\54\117\68", "\30\109\81\85\29\109"),LUAOBFUSACTOR_DECRYPT_STR_0("\207\99\85\181\34\215\255\250\49\27\246\4\223\251\250", "\156\159\17\52\214\86\190"),LUAOBFUSACTOR_DECRYPT_STR_0("\157\227\178\168\238\187", "\220\206\143\221"),LUAOBFUSACTOR_DECRYPT_STR_0("\181\113\34\3\152\153", "\178\230\29\77\119\184\172")};
local CONFIG_KEYS = {LUAOBFUSACTOR_DECRYPT_STR_0("\241\187\12\26\98\244\225", "\152\149\222\106\123\23"),LUAOBFUSACTOR_DECRYPT_STR_0("\222\41\251\83", "\213\189\70\150\35"),LUAOBFUSACTOR_DECRYPT_STR_0("\95\71\117\11\91\92\119\13", "\104\47\53\20"),LUAOBFUSACTOR_DECRYPT_STR_0("\176\64\142\8\232", "\111\195\44\225\124\220"),LUAOBFUSACTOR_DECRYPT_STR_0("\203\74\15\103\254", "\203\184\38\96\19\203")};
local CONFIG_FOLDER = LUAOBFUSACTOR_DECRYPT_STR_0("\58\122\124\76\192\32\76\122\78\192\63\122\126\82", "\174\89\19\25\33");
local META_FILE_FLAT = LUAOBFUSACTOR_DECRYPT_STR_0("\44\27\87\67\249\158\52\45\16\83\66\251\184\6\42\6\83\0\253\148\4\33", "\107\79\114\50\46\151\231");
local hasWriteFile = type(writefile) == LUAOBFUSACTOR_DECRYPT_STR_0("\63\179\187\42\158\48\184\206", "\160\89\198\213\73\234\89\215");
local hasReadFile = type(readfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\78\100\186\253\209\65\126\186", "\165\40\17\212\158");
local hasIsFile = type(isfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\227\204\6\48\50\236\214\6", "\70\133\185\104\83");
local hasDelFile = type(delfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\2\80\74\41\221\13\74\74", "\169\100\37\36\74");
local hasMakeDir = type(makefolder) == LUAOBFUSACTOR_DECRYPT_STR_0("\6\146\172\83\20\142\173\94", "\48\96\231\194");
local hasIsDir = type(isfolder) == LUAOBFUSACTOR_DECRYPT_STR_0("\206\79\0\46\13\209\160\141", "\227\168\58\110\77\121\184\207");
local useSubFolder = false;
if hasMakeDir then
	local okDir = pcall(function()
		if not (hasIsDir and isfolder(CONFIG_FOLDER)) then
			makefolder(CONFIG_FOLDER);
		end
	end);
	if (okDir and (not hasIsDir or isfolder(CONFIG_FOLDER))) then
		useSubFolder = true;
	end
end
local function getConfigPath(slotIdx)
	local key = CONFIG_KEYS[slotIdx] or LUAOBFUSACTOR_DECRYPT_STR_0("\127\57\185\65\164\215\101", "\197\27\92\223\32\209\187\17");
	if useSubFolder then
		return CONFIG_FOLDER .. LUAOBFUSACTOR_DECRYPT_STR_0("\76\93\193\250\15\83\252\255\22\90\207\232\60", "\155\99\63\163") .. key .. LUAOBFUSACTOR_DECRYPT_STR_0("\204\219\178\130\183", "\228\226\177\193\237\217");
	end
	return LUAOBFUSACTOR_DECRYPT_STR_0("\55\185\38\235\58\169\28\228\54\177\47\234\11", "\134\84\208\67") .. key .. LUAOBFUSACTOR_DECRYPT_STR_0("\93\166\149\83\29", "\60\115\204\230");
end
local function getMetaPath()
	if useSubFolder then
		return CONFIG_FOLDER .. LUAOBFUSACTOR_DECRYPT_STR_0("\168\56\233\113\235\54\212\116\242\63\231\99\216\55\238\100\230\116\225\99\232\52", "\16\135\90\139");
	end
	return META_FILE_FLAT;
end
local function fsFileExists(path)
	if hasIsFile then
		local ok, ex = pcall(isfile, path);
		if ok then
			return ex == true;
		end
	end
	if hasReadFile then
		local ok, body = pcall(readfile, path);
		return ok and (type(body) == LUAOBFUSACTOR_DECRYPT_STR_0("\71\96\20\58\64\83", "\24\52\20\102\83\46\52")) and (#body > 0);
	end
	return false;
end
local cfgSlotIdx = 1;
local cfgAutoLoad = true;
local uiHandles = {};
local cardHandles = {};
local configCard = nil;
local function setCfgStatus(msg)
	if (configCard and configCard['StatusLabel']) then
		configCard['StatusLabel']['Text'] = tostring(msg);
	end
end
local function saveMeta()
	if not hasWriteFile then
		return;
	end
	local okEnc, raw = pcall(function()
		return HttpService:JSONEncode({[LUAOBFUSACTOR_DECRYPT_STR_0("\215\35\46\48\38\192\55", "\111\164\79\65\68")]=cfgSlotIdx,[LUAOBFUSACTOR_DECRYPT_STR_0("\199\204\151\209\2\229\199\221", "\138\166\185\227\190\78")]=cfgAutoLoad});
	end);
	if (okEnc and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\216\96\215\62\92\36", "\121\171\20\165\87\50\67"))) then
		pcall(writefile, getMetaPath(), raw);
	end
end
local function loadMeta()
	if not hasReadFile then
		return;
	end
	local mp = getMetaPath();
	if not fsFileExists(mp) then
		return;
	end
	local okR, raw = pcall(readfile, mp);
	if not (okR and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\213\44\171\63\183\5", "\98\166\88\217\86\217")) and (#raw > 0)) then
		return;
	end
	local okD, data = pcall(function()
		return HttpService:JSONDecode(raw);
	end);
	if (okD and (type(data) == LUAOBFUSACTOR_DECRYPT_STR_0("\226\247\123\13\131", "\188\150\150\25\97\230"))) then
		if (type(data.slotIdx) == LUAOBFUSACTOR_DECRYPT_STR_0("\212\156\82\0\9\255", "\141\186\233\63\98\108")) then
			cfgSlotIdx = math.clamp(math.floor(data.slotIdx), 1, #CONFIG_SLOTS);
		end
		if (type(data.autoLoad) == LUAOBFUSACTOR_DECRYPT_STR_0("\243\229\35\186\32\240\228", "\69\145\138\76\214")) then
			cfgAutoLoad = data['autoLoad'];
		end
	end
end
local function syncAllUiFromState()
	for key, card in pairs(cardHandles) do
		if (card and (type(card.SetState) == LUAOBFUSACTOR_DECRYPT_STR_0("\118\218\135\138\171\31\127\193", "\118\16\175\233\233\223")) and (type(state[key]) == LUAOBFUSACTOR_DECRYPT_STR_0("\137\139\58\183\235\138\115", "\29\235\228\85\219\142\235"))) then
			pcall(function()
				card:SetState(state[key]);
			end);
		end
	end
	for key, ctrl in pairs(uiHandles) do
		if (ctrl and (type(ctrl.Set) == LUAOBFUSACTOR_DECRYPT_STR_0("\59\193\180\222\99\71\40\92", "\50\93\180\218\189\23\46\71")) and (state[key] ~= nil)) then
			pcall(ctrl.Set, state[key]);
		end
	end
	if not state['courtHud'] then
		hudPill['Visible'] = false;
	end
	if not state['espOn'] then
		clearEsp();
	end
	applyFullbright(state.fullbright);
	applyLocalBlockBoost(state['alwaysBlock'] and state['localBlockBoost'] and (LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\243\165\79\79\76\245\76", "\40\190\196\59\44\36\188")) == nil));
	if not state['lobbySpeedOn'] then
		local char = LocalPlayer['Character'];
		local hum = char and char:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\20\80\209\181\244\114\4\56", "\109\92\37\188\212\154\29"));
		if hum then
			hum['WalkSpeed'] = 16;
		end
	end
end
local function saveConfig(slotIdx)
	if not hasWriteFile then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\34\220\228\214\63\91\18\238\173\207\48\88\8\234\228\139\52\66\1\236\177\215\62\72\68\231\165\208\113\84\11\175\179\209\56\78\1\233\173\207\52\19", "\58\100\143\196\163\81"));
		return false;
	end
	local idx = slotIdx or cfgSlotIdx;
	local payload = {};
	for k in pairs(DEFAULT_STATE) do
		payload[k] = state[k];
	end
	local okEnc, raw = pcall(function()
		return HttpService:JSONEncode(payload);
	end);
	if not (okEnc and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\9\86\49\170\49\78", "\110\122\34\67\195\95\41\133"))) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\70\176\77\79\150\115\176\82\70\211\113\235\27\96\229\90\159\27\79\216\118\190\95\79\150\112\163\73\69\196", "\182\21\209\59\42"));
		return false;
	end
	local path = getConfigPath(idx);
	local okW, wErr = pcall(writefile, path, raw);
	if not okW then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\132\86\211\24\97\184\182\94\201\24\37\228\247", "\222\215\55\165\125\65") .. tostring(wErr));
		return false;
	end
	saveMeta();
	setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\31\208\208\31\246\155\173", "\42\76\177\166\122\146\161\141") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\129\143\3\207\108\122\177", "\22\197\234\101\174\25")));
	return true;
end
local function loadConfig(slotIdx, silentIfMissing)
	if not hasReadFile then
		if not silentIfMissing then
			setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\11\7\229\201\120\174\193\135\36\56\164\222\122\170\151\206\40\44\160\223\99\187\216\148\109\60\164\207\54\161\216\198\63\49\164\216\112\166\219\131\100", "\230\77\84\197\188\22\207\183"));
		end
		return false;
	end
	local idx = slotIdx or cfgSlotIdx;
	local path = getConfigPath(idx);
	if not fsFileExists(path) then
		if not silentIfMissing then
			setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\215\27\134\239\141\183\245\49\185\23\201\242\138\168\247\117\255\27\212\166\204", "\85\153\116\166\156\236\193\144") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\128\229\75\178\241\12\176", "\96\196\128\45\211\132")));
		end
		return false;
	end
	local okR, raw = pcall(readfile, path);
	if not (okR and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\38\153\105\86\220\168", "\184\85\237\27\63\178\207\212")) and (#raw > 0)) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\36\86\8\91\72\95\8\86\4\92\13\5\72\92\4\79\28\64\73\80\26\25\28\81\26\92\8\91\9\91\5\90\72\95\0\83\13", "\63\104\57\105"));
		return false;
	end
	local okD, parsed = pcall(function()
		return HttpService:JSONDecode(raw);
	end);
	if not (okD and (type(parsed) == LUAOBFUSACTOR_DECRYPT_STR_0("\31\134\166\72\14", "\36\107\231\196"))) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\113\186\163\131\29\179\163\142\81\176\166\221\29\188\172\145\92\185\171\131\29\159\145\168\115", "\231\61\213\194"));
		return false;
	end
	local applied = 0;
	for k, defVal in pairs(DEFAULT_STATE) do
		local v = parsed[k];
		if (type(v) == type(defVal)) then
			state[k] = v;
			applied = applied + 1;
		end
	end
	syncAllUiFromState();
	saveMeta();
	setCfgStatus(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\37\162\60\119\12\169\103\51\76\190\125\59\76\169\125\120\12\180\46\58", "\19\105\205\93"), CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\141\13\216\128\42\165\28", "\95\201\104\190\225"), applied));
	return true;
end
local function resetConfigToDefaults()
	for k, v in pairs(DEFAULT_STATE) do
		state[k] = v;
	end
	syncAllUiFromState();
	setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\157\206\210\203\187\139\213\193\239\207\196\200\174\222\205\218\188", "\174\207\171\161"));
end
local function deleteConfig(slotIdx)
	local idx = slotIdx or cfgSlotIdx;
	local path = getConfigPath(idx);
	if not fsFileExists(path) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\195\241\25\251\241\217\234\190\25\252\184\211\232\242\8\231\253\151\235\241\31\169\184", "\183\141\158\109\147\152") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\8\12\224\13\57\5\242", "\108\76\105\134")));
		return;
	end
	if hasDelFile then
		local ok = pcall(delfile, path);
		setCfgStatus((ok and (LUAOBFUSACTOR_DECRYPT_STR_0("\207\192\189\228\218\238\193\235\161", "\174\139\165\209\129") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\135\182\228\192\211\15\100", "\24\195\211\130\161\166\99\16")))) or LUAOBFUSACTOR_DECRYPT_STR_0("\98\6\229\41\71\19\6\5\232\37\95\19\66", "\118\38\99\137\76\51"));
	elseif hasWriteFile then
		pcall(writefile, path, LUAOBFUSACTOR_DECRYPT_STR_0("\230\59", "\64\157\70\101\114\105"));
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\99\164\162\226\2\69\172\253\163", "\112\32\200\199\131") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\8\85\90\185\214\167\54", "\66\76\48\60\216\163\203")));
	end
end
loadMeta();
local tabOffense = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\149\128\127\246\81\221\33", "\68\218\230\25\147\63\174"), "O");
local tabDefense = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\137\47\85\73\184\190\47", "\214\205\74\51\44"), "D");
local tabMisc = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\204\69\241\233\118\246\95\162\186\55\207\88\235\240", "\23\154\44\130\156"), "V");
local tabConfig = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\50\169\163\168\63\20", "\115\113\198\205\206\86"), "C");
local greenCard = hub:CreateModuleCard(tabOffense, {[LUAOBFUSACTOR_DECRYPT_STR_0("\170\86\243\95", "\58\228\55\158")]=LUAOBFUSACTOR_DECRYPT_STR_0("\149\156\196\33\124\138\39\177\140\222", "\85\212\233\176\78\92\205"),[LUAOBFUSACTOR_DECRYPT_STR_0("\110\93\155\225", "\130\42\56\232")]=LUAOBFUSACTOR_DECRYPT_STR_0("\203\160\48\236\13\45\239\185\33\226\83\58\249\245\37\247\0\58\242\180\39\247\0\111\164\237\116\163\77\58\254\176\54\163\71\45\239\176\42\163\6\127\249\187\37\243\83\127\231\180\42\246\65\51\170\167\33\239\69\62\249\176\55\163\65\57\254\176\54\163\74\42\231\165", "\95\138\213\68\131\32"),[LUAOBFUSACTOR_DECRYPT_STR_0("\2\41\178\112\98\43\60\180\80", "\22\74\72\193\35")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\9\97\244\89\34\125\225\92", "\56\76\25\132")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\119\207\162\50\198\95\205\132\40", "\175\62\161\203\70")]=state['autoGreen'],[LUAOBFUSACTOR_DECRYPT_STR_0("\21\211\202\7\60\61\209\240\7\52\40\200\208", "\85\92\189\163\115")]=LUAOBFUSACTOR_DECRYPT_STR_0("\14\190\53\61\39\236\2\61\40\168\41\120\53\236\22\29\115\236\104\104\108", "\88\73\204\80"),[LUAOBFUSACTOR_DECRYPT_STR_0("\1\141\51\78\40\212\41\134\20", "\186\78\227\112\38\73")]=function(v)
	state['autoGreen'] = v;
end});
cardHandles['autoGreen'] = greenCard;
uiHandles['autoRelease'] = greenCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\221\66\233\90\19\72\249\91\248\84\64\127\188\119\189\97\82\104\251\82\233", "\26\156\55\157\53\51"), state.autoRelease, function(v)
	state['autoRelease'] = v;
end);
uiHandles['snapManualGreen'] = greenCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\191\214\23\201\248\125\141\214\3\216\180\16\190\221\26\220\185\67\137", "\48\236\184\118\185\216"), state.snapManualGreen, function(v)
	state['snapManualGreen'] = v;
end);
uiHandles['instantGreen'] = greenCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\204\179\68\36\206\58\241\253\113\49\220\32\165\143\82\60\202\53\246\184", "\84\133\221\55\80\175"), state.instantGreen, function(v)
	state['instantGreen'] = v;
end);
uiHandles['greenPct'] = greenCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\137\230\54\161\194\72\253\202\33\178\194\78\253\175\97\239", "\60\221\135\68\198\167"), 75, 85, state.greenPct, function(v)
	state['greenPct'] = v;
end);
local secCard = hub:CreateModuleCard(tabOffense, {[LUAOBFUSACTOR_DECRYPT_STR_0("\192\188\245\134", "\185\142\221\152\227\34")]=LUAOBFUSACTOR_DECRYPT_STR_0("\122\196\91\246\3\0\242\91\208\69\243\87\42\183\16\240\89\233\87\54\246\84\196\85\246\70\122", "\151\56\165\55\154\35\83"),[LUAOBFUSACTOR_DECRYPT_STR_0("\132\70\22\237", "\142\192\35\101")]=LUAOBFUSACTOR_DECRYPT_STR_0("\247\96\61\172\167\143\190\25\197\102\44\176\167\141\187\23\207\53\62\171\226\130\236\18\211\115\44\173\227\137\190\86\196\112\40\160\239\137\191\86\158\37\108\227\244\152\169\23\218\53\38\167\227\159\229\86\157\53\37\172\228\141\160\86\219\122\45\176", "\118\182\21\73\195\135\236\204"),[LUAOBFUSACTOR_DECRYPT_STR_0("\32\61\9\115\16\12\233\29\47", "\157\104\92\122\32\100\109")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\138\168\198\222\52\38\129\132\173", "\203\195\198\175\170\93\71\237")]=state['antiSteal'],[LUAOBFUSACTOR_DECRYPT_STR_0("\7\69\55\193\88\16\240\29\95\63\193\68\2", "\156\78\43\94\181\49\113")]=LUAOBFUSACTOR_DECRYPT_STR_0("\95\231\202\170\31\76\107\123\230\195\227\25\70\120\113\224\193\177\24", "\25\18\136\164\195\107\35"),[LUAOBFUSACTOR_DECRYPT_STR_0("\199\35\138\71\115\178\198\189\236", "\216\136\77\201\47\18\220\161")]=function(v)
	state['antiSteal'] = v;
end});
cardHandles['antiSteal'] = secCard;
uiHandles['autoCrossOnReach'] = secCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\12\249\63\213\72\255\144\34\255\56\151\41\203\131\52\172\36\212\72\238\135\44\239\35", "\226\77\140\75\186\104\188"), state.autoCrossOnReach, function(v)
	state['autoCrossOnReach'] = v;
end);
uiHandles['autoEvadeReach'] = secCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\152\219\196\48\15\156\216\209\59\74\249\254\194\48\87\176\195\217\43\86", "\47\217\174\176\95"), state.autoEvadeReach, function(v)
	state['autoEvadeReach'] = v;
end);
uiHandles['localUnstealable'] = secCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\139\212\123\66\135\90\107\50\189\220\122\3\176\88\125\102\240\233\99\22\253\100\106\39\187\148", "\70\216\189\22\98\210\52\24"), state.localUnstealable, function(v)
	state['localUnstealable'] = v;
end);
local offHelpCard = hub:CreateModuleCard(tabOffense, {[LUAOBFUSACTOR_DECRYPT_STR_0("\244\222\174\130", "\179\186\191\195\231")]=LUAOBFUSACTOR_DECRYPT_STR_0("\214\57\30\225\247\44\29\164\209\58\20\244\252\45\11\164\191\127\59\235\244\61\23\247", "\132\153\95\120"),[LUAOBFUSACTOR_DECRYPT_STR_0("\149\183\29\46", "\192\209\210\110\77\151\186")]=LUAOBFUSACTOR_DECRYPT_STR_0("\193\22\54\230\191\199\236\6\35\251\191\212\225\16\54\169\172\244\212\67\46\224\241\193\172\67\35\252\235\203\160\2\32\224\243\205\244\10\39\250\179\132\166\67\43\231\236\208\225\13\54\169\251\214\233\1\32\229\250\132\227\12\47\235\240\215", "\164\128\99\66\137\159"),[LUAOBFUSACTOR_DECRYPT_STR_0("\40\136\250\141\23\128\253\189\8", "\222\96\233\137")]=false});
uiHandles['autoClear3pt'] = offHelpCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\152\166\179\16\200\208\252\188\178\181\95\170\246\248\176\189\163\95\219\195\196", "\144\217\211\199\127\232\147"), state.autoClear3pt, function(v)
	state['autoClear3pt'] = v;
end);
uiHandles['autoAbilities'] = offHelpCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\217\58\42\39\149\113\16\77\255\40\59\58\149\100\0\77\244\38\42\33\208\86", "\36\152\79\94\72\181\37\98"), state.autoAbilities, function(v)
	state['autoAbilities'] = v;
end);
offHelpCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\244\215\74\61\216\130\7\12\223\217\74\56\216\220\7\119\134\149\21\114\132\145", "\95\183\184\39"), LUAOBFUSACTOR_DECRYPT_STR_0("\135\42\233", "\98\213\95\135\70\52\224"), function()
	runComboSequence({1,2,3});
end);
offHelpCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\221\172\196\117\91\164\227\235\114\64\233\166\204\121\20\210\166\206\100\20\182\242\132\37\29", "\52\158\195\169\23"), LUAOBFUSACTOR_DECRYPT_STR_0("\72\169\60", "\235\26\220\82\20\230\85\27"), function()
	runComboSequence({1,2});
end);
offHelpCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\171\174\228\192\123\210\225\203\199\124\129\175\237\130\86\137\162\226\130\60\218\236\186\139", "\20\232\193\137\162"), LUAOBFUSACTOR_DECRYPT_STR_0("\16\202\203", "\17\66\191\165\198\135\236\119"), function()
	runComboSequence({2,3});
end);
offHelpCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\44\160\163\17\240\178\172\250\6\163\162\83\210\231\250\212\79\231\255\94\172\161", "\177\111\207\206\115\159\136\140"), LUAOBFUSACTOR_DECRYPT_STR_0("\55\156\30", "\63\101\233\112\116\180\47"), function()
	runComboSequence({1,3});
end);
local blockCard = hub:CreateModuleCard(tabDefense, {[LUAOBFUSACTOR_DECRYPT_STR_0("\237\58\224\23", "\86\163\91\141\114\152")]=LUAOBFUSACTOR_DECRYPT_STR_0("\114\7\99\114\35\64\75\86\127\53\80\0", "\90\51\107\20\19"),[LUAOBFUSACTOR_DECRYPT_STR_0("\169\245\150\236", "\93\237\144\229\143")]=LUAOBFUSACTOR_DECRYPT_STR_0("\33\255\253\28\24\6\18\247\228\17\14\84\85\176\176\11\2\85\28\248\247\89\24\78\26\226\176\27\7\73\22\253\227\89\28\79\1\254\176\9\14\71\30\182\252\28\10\66\89\182\255\9\31\79\26\248\241\21\75\69\29\247\227\28\75\0\85\250\255\26\10\74\85\244\255\22\24\82", "\38\117\150\144\121\107"),[LUAOBFUSACTOR_DECRYPT_STR_0("\5\186\253\9\57\186\250\47\62", "\90\77\219\142")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\195\28\49\56\66\3\127\226", "\26\134\100\65\89\44\103")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\216\237\57\55\173\240\239\31\45", "\196\145\131\80\67")]=state['alwaysBlock'],[LUAOBFUSACTOR_DECRYPT_STR_0("\55\190\15\28\17\233\18\131\18\9\12\253\13", "\136\126\208\102\104\120")]=LUAOBFUSACTOR_DECRYPT_STR_0("\74\143\207\71\182\18\33\17\84\133\205\66\163\18\31\94\119\153\218\25\239\125\19", "\49\24\234\174\35\207\50\93"),[LUAOBFUSACTOR_DECRYPT_STR_0("\35\252\222\128\112\2\245\248\140", "\17\108\146\157\232")]=function(v)
	state['alwaysBlock'] = v;
	applyLocalBlockBoost(v and state['localBlockBoost'] and (LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\102\194\0\238\39\129\79", "\200\43\163\116\141\79")) == nil));
end});
cardHandles['alwaysBlock'] = blockCard;
uiHandles['autoBlockChase'] = blockCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\158\35\41\140\240\215\235\190\37\56\195\131\252\236\176\34\56\145", "\131\223\86\93\227\208\148"), state.autoBlockChase, function(v)
	state['autoBlockChase'] = v;
end);
uiHandles['autoBlockJump'] = blockCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\194\80\162\185\93\159\246\72\166\246\86\245\211\64\183\189\93\153\230\68\178", "\213\131\37\214\214\125"), state.autoBlockJump, function(v)
	state['autoBlockJump'] = v;
end);
uiHandles['manualBlockLead'] = blockCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\11\42\43\170\224\42\107\15\170\236\54\107\21\186\224\45\107\9\186\224\34", "\129\70\75\69\223"), state.manualBlockLead, function(v)
	state['manualBlockLead'] = v;
end);
uiHandles['localBlockBoost'] = blockCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\23\155\163\172\60\205\74\196\240\226\60\167\114\222\231\166\76\253\71\200\231\224\127\234\15", "\143\38\171\147\137\28"), state.localBlockBoost, function(v)
	state['localBlockBoost'] = v;
	applyLocalBlockBoost(state['alwaysBlock'] and v and (LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\253\131\173\240\11\202\208", "\180\176\226\217\147\99\131")) == nil));
end);
local stealCard = hub:CreateModuleCard(tabDefense, {[LUAOBFUSACTOR_DECRYPT_STR_0("\253\184\34\2", "\103\179\217\79")]=LUAOBFUSACTOR_DECRYPT_STR_0("\107\162\8\218\1\191\183\79\182\16\149\7\204\132\95\182\14\209", "\195\42\215\124\181\33\236"),[LUAOBFUSACTOR_DECRYPT_STR_0("\41\92\36\61", "\152\109\57\87\94\69")]=LUAOBFUSACTOR_DECRYPT_STR_0("\216\194\30\172\254\192\81\169\250\223\15\176\254\219\90\232\239\194\6\173\187\192\85\170\245\210\74\160\172\221\71\187\182\223\11\173\186\146\67\161\247\211\5\180\173\158\20\169\236\195\5\227\189\222\85\165\233\196\74\229\254\209\92\169\234\210\25\227\178\221\91\187\252", "\200\153\183\106\195\222\178\52"),[LUAOBFUSACTOR_DECRYPT_STR_0("\26\226\155\14\93\91\38\246\155", "\58\82\131\232\93\41")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\166\79\192\20\83\59\134\83", "\95\227\55\176\117\61")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\49\112\42\95\162\25\114\12\69", "\203\120\30\67\43")]=state['autoSteal'],[LUAOBFUSACTOR_DECRYPT_STR_0("\216\43\68\251\208\240\41\126\251\216\229\48\94", "\185\145\69\45\143")]=LUAOBFUSACTOR_DECRYPT_STR_0("\163\27\21\163", "\188\234\127\121\198"),[LUAOBFUSACTOR_DECRYPT_STR_0("\23\60\48\139\57\60\20\134\60", "\227\88\82\115")]=function(v)
	state['autoSteal'] = v;
end});
cardHandles['autoSteal'] = stealCard;
uiHandles['autoClamp'] = stealCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\98\10\174\168\66\80\79\30\183\183\66\81\66\19\182\231\42\114\77\27\182\162\16", "\19\35\127\218\199\98"), state.autoClamp, function(v)
	state['autoClamp'] = v;
end);
uiHandles['autoLooseBall'] = stealCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\61\238\30\237\92\215\5\237\15\254\74\192\29\247\6\162\63\243\11\241\25", "\130\124\155\106"), state.autoLooseBall, function(v)
	state['autoLooseBall'] = v;
end);
local hudCard = hub:CreateModuleCard(tabMisc, {[LUAOBFUSACTOR_DECRYPT_STR_0("\251\202\251\170", "\223\181\171\150\207\195\150\28")]=LUAOBFUSACTOR_DECRYPT_STR_0("\111\53\246\188\29\12\18\214\138\73\10\122\207\161\10\77\54\163\131\6\72\41", "\105\44\90\131\206"),[LUAOBFUSACTOR_DECRYPT_STR_0("\219\229\161\186", "\94\159\128\210\217\104")]=LUAOBFUSACTOR_DECRYPT_STR_0("\127\247\75\188\80\106\235\110\16\253\15\172\75\126\247\121\85\182\5\176\81\107\252\105\68\182\1\173\90\122\247\58\64\240\10\179\31\57\185\118\95\250\7\179\31\75\236\110\95\235\15\190\83\48\201\104\81\250\18\182\92\122\185\105\68\248\18\255\82\112\253\105", "\26\48\153\102\223\63\31\153"),[LUAOBFUSACTOR_DECRYPT_STR_0("\42\65\254\192\21\73\249\240\10", "\147\98\32\141")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\61\91\243\203\8\82\78\28", "\43\120\35\131\170\102\54")]=true});
uiHandles['courtHud'] = hudCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\103\14\136\162\229\246\196\119\9\137\162\160\163\144\20\41\145\179\183\188\133\77", "\228\52\102\231\214\197\208"), state.courtHud, function(v)
	state['courtHud'] = v;
	if not v then
		hudPill['Visible'] = false;
	end
end);
uiHandles['localSpeedOn'] = hudCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\45\240\112\207\238\203\59\217\17\243\97\138\162\191\12\194\81\208\103\203\233\159\16\213\27\169", "\182\126\128\21\170\138\235\121"), state.localSpeedOn, function(v)
	state['localSpeedOn'] = v;
end);
uiHandles['localSpeedScale'] = hudCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\184\211\56\166\181\3\53\3\143\154\125\254\214\93\97\79", "\102\235\186\85\134\230\115\80"), 10, 28, state.localSpeedScale, function(v)
	state['localSpeedScale'] = v;
end);
uiHandles['localGreenBoost'] = hudCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\122\9\57\94\50\243\48\82\9\48\31\69\221\44\83\3\41\31\58\248\45\84\13\50\22", "\66\55\108\94\63\18\180"), state.localGreenBoost, function(v)
	state['localGreenBoost'] = v;
end);
uiHandles['localNoStumble'] = hudCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\46\136\151\56\103\106\0\152\136\53\43\92\84\203\197\20\43\86\23\134\197\127\11\86\23\140\137\126", "\57\116\237\229\87\71"), state.localNoStumble, function(v)
	state['localNoStumble'] = v;
end);
local lobbyCard = hub:CreateModuleCard(tabMisc, {[LUAOBFUSACTOR_DECRYPT_STR_0("\132\176\224\226", "\39\202\209\141\135\23\142")]=LUAOBFUSACTOR_DECRYPT_STR_0("\211\60\11\8\43\180\191\5\0\25\39\249\243\32\73\76\114\205\241\63\6\11\54", "\152\159\83\105\106\82"),[LUAOBFUSACTOR_DECRYPT_STR_0("\165\195\66\241", "\60\225\166\49\146\169")]=LUAOBFUSACTOR_DECRYPT_STR_0("\3\17\45\40\24\71\24\31\35\33\50\23\42\27\43\102\65\34\28\46\99\106\39\18\35\18\45\56\8\0\39\10\99\106\50\2\46\13\32\36\65\51\38\29\36\47\21\20\111\88\111\41\13\2\46\16\111\63\15\11\32\31\43", "\103\79\126\79\74\97"),[LUAOBFUSACTOR_DECRYPT_STR_0("\146\126\192\64\73\19\174\124\219", "\122\218\31\179\19\62")]=false});
uiHandles['lobbySpeedOn'] = lobbyCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\159\217\207\195\208\225\114\178\218\198\242\217\164\64\183", "\37\211\182\173\161\169\193"), state.lobbySpeedOn, function(v)
	state['lobbySpeedOn'] = v;
	if not v then
		local char = LocalPlayer['Character'];
		local hum = char and char:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\223\47\64\216\38\116\176\243", "\217\151\90\45\185\72\27"));
		if hum then
			hum['WalkSpeed'] = 16;
		end
	end
end);
uiHandles['lobbyWalkSpeed'] = lobbyCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\244\125\235\25\101\211\121\226\22\22\245\125\235\7\83", "\54\163\28\135\114"), 16, 80, state.lobbyWalkSpeed, function(v)
	state['lobbyWalkSpeed'] = v;
end);
uiHandles['espOn'] = lobbyCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\24\215\92\155\75\109\104\254\110\178", "\31\72\187\61\226\46"), state.espOn, function(v)
	state['espOn'] = v;
	if not v then
		clearEsp();
	end
end);
uiHandles['fullbright'] = lobbyCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\229\19\79\222\69\108\45\196\14\87", "\68\163\102\35\178\39\30"), state.fullbright, function(v)
	state['fullbright'] = v;
	applyFullbright(v);
end);
lobbyCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\138\117\214\194\19\186\145\5\254\100\213\135\47\186\129\19\167\48\233\194\2\166\140\31\254\68\211\196\8\176\151", "\113\222\16\186\167\99\213\227"), LUAOBFUSACTOR_DECRYPT_STR_0("\9\28\250\244\110\58\242\245\37\11\239", "\150\78\110\155"), function()
	if LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\172\203\10\224\176\29\183", "\32\229\165\71\129\196\126\223")) then
		return;
	end
	local folder = Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\247\128\199\138\132\193\235\156\202\149\173\218\192\136\200", "\181\163\233\164\225\225"));
	local ticket = folder and folder:GetChildren()[1];
	local char = LocalPlayer['Character'];
	if (ticket and char) then
		pcall(function()
			char:PivotTo(ticket:GetPivot() + Vector3.new(0, 1.5, 0));
		end);
	end
end);
lobbyCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\98\142\45\114\68\203\13\99\69\136\53\55\115\138\51\114\66\138", "\23\48\235\94"), LUAOBFUSACTOR_DECRYPT_STR_0("\73\212\203\73\94\48\217\60\249\217\80", "\178\28\186\184\61\55\83"), function()
	local cam = Workspace['CurrentCamera'];
	local char = LocalPlayer['Character'];
	local hum = char and char:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\236\216\74\61\252\1\252\192", "\149\164\173\39\92\146\110"));
	if cam then
		cam['CameraType'] = Enum['CameraType']['Custom'];
		if hum then
			cam['CameraSubject'] = hum;
		end
	end
end);
lobbyCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\198\41\28\16\27\31\179\20\19\13\19\11\231", "\123\147\71\112\127\122"), LUAOBFUSACTOR_DECRYPT_STR_0("\249\195\142\126\71\200", "\38\172\173\226\17"), function()
	hub:Unload();
end);
local fsReadyStr = (hasWriteFile and hasReadFile and (LUAOBFUSACTOR_DECRYPT_STR_0("\127\20\45\235\84\81\48\175\126\29\35\251\23\81", "\143\45\113\76") .. (CONFIG_SLOTS[cfgSlotIdx] or LUAOBFUSACTOR_DECRYPT_STR_0("\156\189\26\61\173\180\8", "\92\216\216\124")))) or LUAOBFUSACTOR_DECRYPT_STR_0("\125\1\236\85\243\90\36\173\73\241\90\48\160\69\189\84\60\236\84\245\82\33\236\69\229\94\49\185\84\242\73", "\157\59\82\204\32");
configCard = hub:CreateModuleCard(tabConfig, {[LUAOBFUSACTOR_DECRYPT_STR_0("\22\63\238\255", "\209\88\94\131\154\137\138\179")]=LUAOBFUSACTOR_DECRYPT_STR_0("\11\174\202\122\23\36\113\17\41\183\193\110\94\101\113\18\58\174\194\117\18\38\34", "\66\72\193\164\28\126\67\81"),[LUAOBFUSACTOR_DECRYPT_STR_0("\195\41\187\91", "\22\135\76\200\56\70")]=LUAOBFUSACTOR_DECRYPT_STR_0("\190\49\238\33\17\161\129\63\249\32\17\161\140\37\236\43\16\237\130\49\252\104\29\238\159\112\234\33\78\228\153\112\249\40\81\161\175\49\235\47\88\245\143\49\244\40\29\197\152\53\244\55\29\242\136\36\236\45\83\230\158\112\249\39\79\238\158\35\184\55\88\242\158\57\247\42\78", "\129\237\80\152\68\61"),[LUAOBFUSACTOR_DECRYPT_STR_0("\121\169\23\192\11\30\76\82\160", "\56\49\200\100\147\124\119")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\228\63\172\195\216\63\171\229\223", "\144\172\94\223")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\1\23\178\70\42\11\167\67", "\39\68\111\194")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\255\168\238\211\112\182\218\149\243\198\109\162\197", "\215\182\198\135\167\25")]=fsReadyStr});
configCard:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\174\70\228\78\132\78\170\120\159\70\236\65\129\76\170\123\129\70\254", "\40\237\41\138"), CONFIG_SLOTS, cfgSlotIdx, function(idx)
	cfgSlotIdx = idx;
	saveMeta();
	local exists = fsFileExists(getConfigPath(idx));
	setCfgStatus(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\244\120\245\236\16\135\49\233\184\2\130\103\179", "\42\167\20\154\152"), CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\110\251\164\67\100\45\94", "\65\42\158\194\34\17"), (exists and LUAOBFUSACTOR_DECRYPT_STR_0("\41\38\68\9\41", "\142\122\71\50\108\77\141\123")) or LUAOBFUSACTOR_DECRYPT_STR_0("\48\175\239\12\34", "\91\117\194\159\120")));
end);
configCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\59\8\42\23\120\221\43\27\25\126\43\48\253\33\25\9\59\28\117\210\43\20\27\55\31\117\254\42\90\46\42\25\39\229", "\68\122\125\94\120\85\145"), cfgAutoLoad, function(v)
	cfgAutoLoad = v;
	saveMeta();
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\36\29\217\91\136\250\175\5\14\202\80\220\153\137\18\8\219\87\198\222\169\87\8\192\30\251\213\181\3", "\218\119\124\175\62\168\185"), LUAOBFUSACTOR_DECRYPT_STR_0("\150\241\94\193\229\211\71\202\163\249\79", "\164\197\144\40"), function()
	saveConfig(cfgSlotIdx);
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\175\255\171\143\157\133\134\228\190\130\211\177\144\176\172\153\210\187\195\195\166\132\201", "\214\227\144\202\235\189"), LUAOBFUSACTOR_DECRYPT_STR_0("\193\170\134\127\80\144\92\50\235\172\128", "\92\141\197\231\27\112\211\51"), function()
	loadConfig(cfgSlotIdx, false);
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\212\250\153\166\197\166\222\134\175\145\213\250\158\183\216\232\248\153\227\197\233\191\174\166\215\231\234\134\183\194", "\177\134\159\234\195"), LUAOBFUSACTOR_DECRYPT_STR_0("\143\238\44\165\221", "\169\221\139\95\192"), function()
	resetConfigToDefaults();
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\250\142\115\58\54\35\158\184\126\41\39\34\158\184\115\48\54\102\248\130\115\58", "\70\190\235\31\95\66"), LUAOBFUSACTOR_DECRYPT_STR_0("\158\231\22\227\241\191", "\133\218\130\122\134"), function()
	deleteConfig(cfgSlotIdx);
end);
if cfgAutoLoad then
	loadConfig(cfgSlotIdx, true);
end
task.spawn(function()
	while hub:IsRunning() do
		pcall(function()
			local s = liveState;
			local me = ((type(s) == LUAOBFUSACTOR_DECRYPT_STR_0("\40\254\225\200\217", "\88\92\159\131\164\188\195")) and liveIdx and (type(s.players) == LUAOBFUSACTOR_DECRYPT_STR_0("\148\47\189\71\210", "\189\224\78\223\43\183\139")) and s['players'][liveIdx]) or nil;
			local inMatch = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\7\242\167\23\213\45\244", "\161\78\156\234\118")) == true;
			if (s and me and inMatch and Court and Sim and Config) then
				local okD, distFt = pcall(Court.distHoop, me.x, me.y);
				distFt = (okD and tonumber(distFt)) or 0;
				local ok3, is3 = pcall(Court.isThree, me.x, me.y);
				local rangeLim = ((type(Config.play) == LUAOBFUSACTOR_DECRYPT_STR_0("\179\182\203\208\162", "\188\199\215\169")) and tonumber(Config['play'].range)) or 36;
				local zoneTag = ((distFt > rangeLim) and LUAOBFUSACTOR_DECRYPT_STR_0("\211\38\109", "\136\156\105\63\27")) or (ok3 and is3 and LUAOBFUSACTOR_DECRYPT_STR_0("\72\188\77", "\84\123\236\25")) or LUAOBFUSACTOR_DECRYPT_STR_0("\162\187\158", "\213\144\235\202\119\204");
				local okG, gw, contest = pcall(Sim.greenWindow, s, me);
				gw = (okG and tonumber(gw)) or 0.04;
				contest = (okG and tonumber(contest)) or 0;
				local okM, mVal = pcall(Sim.meter, me);
				local pct = (me['gather'] and okM and tonumber(mVal) and math.floor((mVal * 100) + 0.5)) or 0;
				local opp, oppD = nearestOpponent(s, me);
				if state['courtHud'] then
					hudPill['Visible'] = true;
					local inWin = me['gather'] and okM and tonumber(mVal) and (math.abs(mVal - (state['greenPct'] / 100)) <= gw);
					pillLabel['TextColor3'] = (inWin and Color3.fromRGB(110, 255, 165)) or Color3.fromRGB(228, 234, 248);
					pillStroke['Color'] = (inWin and Color3.fromRGB(80, 220, 140)) or Color3.fromRGB(52, 66, 98);
					pillLabel['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\7\49\237\30\114\99\8\109\73\216\44\60\99\5\102\11\151\106\52\99\101\12\52\250\112\104\102\73\102\93\158\54\104\20\100\13\66\158\97\103\110\8\109\73\216\111\109\99\81\99\59\241\4\28\6\126\23\66\158\111\44\102\8", "\45\67\120\190\74\72\67"), distFt, zoneTag, pct, gw * 100, math.floor((contest * 100) + 0.5));
				end
				if greenCard['StatusLabel'] then
					greenCard['StatusLabel']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\101\49\173\185\185\188\239\251\39\39\249\255\185\205\234\172\101\98\241\229\188\155\174\172\110\115\235\163\237\200\242\169\8\45\225\161\163\200\171\237\101\103", "\137\64\66\141\197\153\232\142"), (state['autoGreen'] and LUAOBFUSACTOR_DECRYPT_STR_0("\34\194\47\163\140", "\232\99\176\66\198")) or LUAOBFUSACTOR_DECRYPT_STR_0("\195\39\46", "\76\140\65\72\102\27\237\153"), state.greenPct, zoneTag, distFt, pct);
				end
				if secCard['StatusLabel'] then
					secCard['StatusLabel']['Text'] = (opp and string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\100\223\23\192\210\18\170\10\254\19\212\141\65\251\4\139\16\212\195\68\173", "\222\42\186\118\178\183\97"), oppD, (((tonumber(opp.reach) or 0) > 0) and LUAOBFUSACTOR_DECRYPT_STR_0("\29\215\118\175\124\207\108\163\115\203\5\183", "\234\61\140\36")) or "")) or LUAOBFUSACTOR_DECRYPT_STR_0("\15\210\250\118\10\39\216\180\118\10\51\157\181\124\79\34\210\175\96\27", "\111\65\189\218\18");
				end
				if blockCard['StatusLabel'] then
					local okHold, holder = pcall(Sim.holder, s);
					holder = (okHold and holder) or nil;
					local oppGather = (holder and (holder['team'] ~= me['team']) and holder['gather'] and LUAOBFUSACTOR_DECRYPT_STR_0("\112\99\52\26\63\117\129\100\10", "\207\35\43\123\85\107\60")) or ((type(s.ball) == LUAOBFUSACTOR_DECRYPT_STR_0("\100\171\162\230\124", "\25\16\202\192\138")) and (s['ball']['state'] == LUAOBFUSACTOR_DECRYPT_STR_0("\238\195\162\246", "\148\157\171\205\130\201")) and LUAOBFUSACTOR_DECRYPT_STR_0("\10\250\52\8\248\196", "\150\67\180\20\73\177")) or LUAOBFUSACTOR_DECRYPT_STR_0("\164\28\22\72", "\45\237\120\122");
					blockCard['StatusLabel']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\146\251\226\48\151\199\178\60\141\168\231\63\151\244\226\1\216\236\167\118\151\173\177", "\76\183\136\194"), (state['alwaysBlock'] and LUAOBFUSACTOR_DECRYPT_STR_0("\91\244\232\61\84", "\116\26\134\133\88\48\47")) or LUAOBFUSACTOR_DECRYPT_STR_0("\49\199\166", "\18\126\161\192\132\221"), oppGather, ((LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\114\41\186\7\94\118\44", "\54\63\72\206\100")) == nil) and state['localBlockBoost'] and LUAOBFUSACTOR_DECRYPT_STR_0("\251\80\72\58\180\43\152\28", "\27\168\57\37\26\133")) or LUAOBFUSACTOR_DECRYPT_STR_0("\30\175\110\190\210\63\234\76\173\214\38", "\183\77\202\28\200"));
				end
				if stealCard['StatusLabel'] then
					local okHold, holder = pcall(Sim.holder, s);
					holder = (okHold and holder) or nil;
					if (holder and (holder['team'] ~= me['team']) and (type(Sim.handPos) == LUAOBFUSACTOR_DECRYPT_STR_0("\17\38\135\11\3\58\134\6", "\104\119\83\233"))) then
						local okHP, hx, hy = pcall(Sim.handPos, holder);
						if (okHP and hx and hy) then
							stealCard['StatusLabel']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\218\232\55\98\107\244\246\35\120\3\176\182\118\36\69\225\184\59\98\112\240\251\50\48\70\175\184\98\108\18\243\235", "\35\149\152\71\66"), dist2D(me.x, me.y, hx, hy), ((type(s.ball) == LUAOBFUSACTOR_DECRYPT_STR_0("\13\233\64\188\63", "\90\121\136\34\208")) and tonumber(s['ball'].secure)) or 0);
						end
					else
						stealCard['StatusLabel']['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\232\8\83\27\201\29\80\94\136\78\121\17\200\29\80", "\126\167\110\53");
					end
				end
			else
				hudPill['Visible'] = false;
			end
			if (state['lobbySpeedOn'] and not inMatch) then
				local char = LocalPlayer['Character'];
				local hum = char and char:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\21\5\35\249\210\48\52\20", "\95\93\112\78\152\188"));
				if hum then
					hum['WalkSpeed'] = state['lobbyWalkSpeed'];
				end
			end
			if state['espOn'] then
				local myChar = LocalPlayer['Character'];
				local myHrp = myChar and myChar:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\233\224\136\20\234\177\219\197\199\138\26\240\142\211\211\225", "\178\161\149\229\117\132\222"));
				for _, plr in ipairs(Players:GetPlayers()) do
					if ((plr ~= LocalPlayer) and plr['Character']) then
						local tHrp = plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\160\206\208\173\175\25\175\39\186\212\210\184\145\23\180\55", "\67\232\187\189\204\193\118\198"));
						if tHrp then
							local b = espTags[plr];
							if (not b or not b['Parent']) then
								b = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\169\39\185\44\57\13\238\153\42\146\53\50", "\143\235\78\213\64\91\98"));
								b['Size'] = UDim2.fromOffset(140, 28);
								b['StudsOffset'] = Vector3.new(0, 3.2, 0);
								b['AlwaysOnTop'] = true;
								local tl = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\185\77\156\253\92\183\143\77\136", "\214\237\40\228\137\16"));
								tl['Size'] = UDim2.fromScale(1, 1);
								tl['BackgroundTransparency'] = 1;
								tl['Font'] = Enum['Font']['GothamBold'];
								tl['TextSize'] = 12;
								tl['TextColor3'] = Color3.fromRGB(235, 240, 255);
								tl['TextStrokeTransparency'] = 0.35;
								tl['Parent'] = b;
								espTags[plr] = b;
							end
							b['Adornee'] = tHrp;
							b['Parent'] = hub['ScreenGui'];
							local tl = b:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\177\230\247\205\47\167\135\230\227", "\198\229\131\143\185\99"));
							if (tl and myHrp) then
								tl['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\20\159\232\72\20\136\165\78", "\19\49\236\200"), plr.DisplayName, math.floor((tHrp['Position'] - myHrp['Position']).Magnitude));
							end
						end
					end
				end
				for plr, b in pairs(espTags) do
					if not plr['Parent'] then
						if b then
							pcall(function()
								b:Destroy();
							end);
						end
						espTags[plr] = nil;
					end
				end
			end
		end);
		task.wait(0.1);
	end
end);
hub:OnUnload(function()
	if (HUD and origHudUpdate and canWriteTable(HUD)) then
		pcall(function()
			HUD['update'] = origHudUpdate;
		end);
	end
	if (FX and origFxMeter and canWriteTable(FX)) then
		pcall(function()
			FX['meter'] = origFxMeter;
		end);
	end
	if (Input and origInputPoll and canWriteTable(Input)) then
		pcall(function()
			Input['poll'] = origInputPoll;
		end);
	end
	applyLocalBlockBoost(false);
	if ((type(liveState) == LUAOBFUSACTOR_DECRYPT_STR_0("\234\54\244\187\225", "\218\158\87\150\215\132")) and liveIdx and (type(liveState.players) == LUAOBFUSACTOR_DECRYPT_STR_0("\239\31\219\238\51", "\173\155\126\185\130\86\66")) and liveState['players'][liveIdx]) then
		restoreLocalMods(liveState['players'][liveIdx]);
	end
	clearEsp();
	if state['lobbySpeedOn'] then
		local char = LocalPlayer['Character'];
		local hum = char and char:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\205\179\183\198\134\227\236\162", "\140\133\198\218\167\232"));
		if hum then
			hum['WalkSpeed'] = 16;
		end
	end
	if state['fullbright'] then
		applyFullbright(false);
	end
	if (sharedTable['__CiemnyActiveHub'] == hub) then
		sharedTable['__CiemnyActiveHub'] = nil;
	end
end);
print(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\142\45\189\120\137\187\55\250\106\144\179\19\244\81\139\180\42\177\121\196\151\47\167\118\129\161\44\181\113\136\245\10\161\120\136\166\110\162\56\151\245\33\186\61\180\185\47\183\120\173\177\110\241\121", "\228\213\78\212\29"), HUB_VERSION, game.PlaceId));
