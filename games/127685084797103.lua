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
local HUB_VERSION = LUAOBFUSACTOR_DECRYPT_STR_0("\114\131\122\139\173", "\156\67\173\74\165");
local Players = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\4\187\72\15\185\52\85", "\38\84\215\41\118\220\70"));
local ReplicatedStorage = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\98\19\50\30\247\83\23\54\23\250\99\2\45\0\255\87\19", "\158\48\118\66\114"));
local RunService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\153\49\30\5\118\183\237\162\39\21", "\155\203\68\112\86\19\197"));
local UserInputService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\115\206\51\238\105\118\245\237\82\238\51\238\86\113\230\253", "\152\38\189\86\156\32\24\133"));
local HttpService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\212\67\179\86\207\82\181\80\245\84\162", "\38\156\55\199"));
local Lighting = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\132\116\123\32\7\125\244\68", "\35\200\29\28\72\115\20\154"));
local Workspace = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\46\176\195\212\158\60\53\26\186", "\84\121\223\177\191\237\76"));
local okVu, VirtualUser = pcall(function()
	return game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\141\95\219\180\47\81\60\244\168\83\219", "\161\219\54\169\192\90\48\80"));
end);
if not okVu then
	VirtualUser = nil;
end
local LocalPlayer = Players['LocalPlayer'];
if not LocalPlayer then
	return;
end
local sharedTable = ((type(getgenv) == LUAOBFUSACTOR_DECRYPT_STR_0("\79\87\14\38\93\75\15\43", "\69\41\34\96")) and getgenv()) or _G;
if (sharedTable['__CiemnyActiveHub'] and (type(sharedTable['__CiemnyActiveHub'].Unload) == LUAOBFUSACTOR_DECRYPT_STR_0("\186\214\217\9\22\34\179\205", "\75\220\163\183\106\98"))) then
	pcall(function()
		sharedTable['__CiemnyActiveHub']:Unload();
	end);
end
local HubUI = ((type(getgenv) == LUAOBFUSACTOR_DECRYPT_STR_0("\4\175\133\52\205\11\181\133", "\185\98\218\235\87")) and getgenv()['_CiemnyHubUI']) or _G['_CiemnyHubUI'] or nil;
if not HubUI then
	local okGet, src = pcall(function()
		return game:HttpGet(REPO_BASE .. LUAOBFUSACTOR_DECRYPT_STR_0("\200\51\53\227\145\191\194\114\43\243\223", "\202\171\92\71\134\190"));
	end);
	if (not okGet or (type(src) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\58\213\62\129\39\198", "\232\73\161\76")) or (#src == 0)) then
		warn(LUAOBFUSACTOR_DECRYPT_STR_0("\128\218\75\88\19\181\192\12\74\10\189\228\2\107\17\183\213\71\68\28\186\213\78\29\45\178\221\71\78\9\178\201\71\7\94\189\216\75\81\27\191\153\86\82\94\189\220\86\94\22\251\218\77\79\27\244\204\75\19\18\174\216", "\126\219\185\34\61"));
		return;
	end
	local fn, err = loadstring(src);
	if not fn then
		warn(LUAOBFUSACTOR_DECRYPT_STR_0("\55\205\87\119\115\121\234\169\27\218\88\79\62\65\252\235\0\203\71\112\127\123\255\167\63\199\90\119\109\96\250\247\9\148\30\90\107\117\198\206\76\205\81\127\110\126\255\226\76\200\95\123\114\114\247\189\76", "\135\108\174\62\18\30\23\147") .. tostring(err));
		return;
	end
	local okRun, res = pcall(fn);
	if (not okRun or (type(res) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\162\232\40\199\29", "\167\214\137\74\171\120\206\83"))) then
		warn(LUAOBFUSACTOR_DECRYPT_STR_0("\176\243\59\88\245\169\146\190\37\73\254\154\203\198\61\81\244\162\146\242\51\81\244\231\184\249\54\88\235\176\130\224\55\7\184\143\158\242\7\116\184\174\133\249\38\29\254\166\130\252\55\89\162\231", "\199\235\144\82\61\152") .. tostring(res));
		return;
	end
	HubUI = res;
end
local mainIdentity = ((type(getthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\1\3\183\40\19\31\182\37", "\75\103\118\217")) and select(2, pcall(getthreadidentity))) or nil;
local function restoreCap()
	if ((type(setthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\193\65\126\23\173\23\200\90", "\126\167\52\16\116\217")) and (type(mainIdentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\198\59\45\130\177\11", "\156\168\78\64\224\212\121"))) then
		pcall(setthreadidentity, mainIdentity);
	end
end
local function withGameCap(fn, a1, a2, a3, a4, a5)
	if (type(fn) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\1\251\171\205\19\231\170\192", "\174\103\142\197")) then
		return false;
	end
	if (type(setthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\80\61\81\59\49\87\247\88", "\152\54\72\63\88\69\62")) then
		pcall(setthreadidentity, 2);
	end
	local ok, r1, r2 = pcall(fn, a1, a2, a3, a4, a5);
	restoreCap();
	return ok, r1, r2;
end
local function safeRequire(inst)
	if (not inst or not inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\249\203\234\73\216\193\221\95\198\205\254\72", "\60\180\164\142"))) then
		return nil;
	end
	local ok, res = pcall(require, inst);
	restoreCap();
	if (ok and (res ~= nil)) then
		return res;
	end
	if (type(setthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\94\75\11\42\51\228\29\86", "\114\56\62\101\73\71\141")) then
		pcall(setthreadidentity, 2);
		local ok2, res2 = pcall(require, inst);
		restoreCap();
		if (ok2 and (res2 ~= nil)) then
			return res2;
		end
	end
	return nil;
end
local function canWriteTable(tbl)
	if (type(tbl) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\172\232\217\200\189", "\164\216\137\187")) then
		return false;
	end
	if ((type(table.isfrozen) == LUAOBFUSACTOR_DECRYPT_STR_0("\212\243\63\177\178\247\4\220", "\107\178\134\81\210\198\158")) and table.isfrozen(tbl)) then
		return false;
	end
	return true;
end
local GameFolder = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\31\15\143\195", "\202\88\110\226\166")) or ReplicatedStorage:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\228\14\143\242", "\170\163\111\226\151"), 10);
if not GameFolder then
	warn(LUAOBFUSACTOR_DECRYPT_STR_0("\42\51\187\61\67\57\48\95\39\166\62\115\119\31\30\60\190\61\87\53\40\29\60\242\11\71\51\44\2\39\187\40\75\109\105\35\53\162\52\71\52\40\5\53\182\11\90\56\59\16\55\183\118\105\54\36\20\112\188\55\90\119\47\30\37\188\60", "\73\113\80\210\88\46\87"));
	return;
end
local Config = safeRequire(GameFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\162\35\195\20\238\134", "\135\225\76\173\114"), 5));
local BallMath = safeRequire(GameFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\56\236\180\188\129\188\179\18", "\199\122\141\216\208\204\221"), 5));
local Stats = safeRequire(GameFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\158\201\17\228\107", "\150\205\189\112\144\24"), 5));
local ClientDir = GameFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\6\136\182\73\10\156", "\112\69\228\223\44\100\232\113")) or GameFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\247\19\14\214\184\104", "\230\180\127\103\179\214\28"), 5);
local Controls = (ClientDir and safeRequire(ClientDir:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\175\10\81\82\246\78\236\159", "\128\236\101\63\38\132\33"), 5))) or nil;
local BallView = (ClientDir and safeRequire(ClientDir:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\142\168\29\72\128\226\202\187", "\175\204\201\113\36\214\139"), 5))) or nil;
local CourtView = (ClientDir and safeRequire(ClientDir:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\100\195\32\206\16\113\197\48\203", "\100\39\172\85\188"), 5))) or nil;
local Remotes = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\159\125\180\143\39\168\107", "\83\205\24\217\224")) or ReplicatedStorage:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\212\192\192\50\242\192\222", "\93\134\165\173"), 10);
local MatchState = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\147\243\213\193\50\253\166\127\170\247", "\30\222\146\161\162\90\174\210")) or ReplicatedStorage:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\200\79\100\9\237\125\100\11\241\75", "\106\133\46\16"), 10);
if not (Config and BallMath and Stats and Controls) then
	warn(LUAOBFUSACTOR_DECRYPT_STR_0("\99\35\122\249\87\78\65\110\100\232\92\125\24\22\124\240\86\69\65\34\114\240\86\0\107\41\119\249\73\87\81\48\118\166\26\77\81\51\96\245\84\71\24\35\124\238\95\0\127\33\126\249\26\77\87\36\102\240\95\83", "\32\56\64\19\156\58"));
	return;
end
local hub = HubUI.CreateHub({[LUAOBFUSACTOR_DECRYPT_STR_0("\125\201\232\83\105\250\143\72\220", "\224\58\168\133\54\58\146")]=LUAOBFUSACTOR_DECRYPT_STR_0("\111\89\71\241\112\159\133\10\85\90\11\206\124\130\130\24\78\95\91\248", "\107\57\54\43\157\21\230\231"),[LUAOBFUSACTOR_DECRYPT_STR_0("\237\142\3\230\176\211\193", "\175\187\235\113\149\217\188")]=HUB_VERSION,[LUAOBFUSACTOR_DECRYPT_STR_0("\27\186\136\98\226\116\125", "\24\92\207\225\44\131\25")]=LUAOBFUSACTOR_DECRYPT_STR_0("\104\218\189\65\21\100\99\198\186\107\14\116", "\29\43\179\216\44\123"),[LUAOBFUSACTOR_DECRYPT_STR_0("\153\208\51\79\178\203\36\101\179\207\41\88\184", "\44\221\185\64")]=LUAOBFUSACTOR_DECRYPT_STR_0("\10\181\93\120\43\36\213\17\90\42", "\19\97\135\40\63")});
if not hub then
	return;
end
sharedTable['__CiemnyActiveHub'] = hub;
sharedTable['_CiemnyVSOrigs'] = sharedTable['_CiemnyVSOrigs'] or {};
local origStore = sharedTable['_CiemnyVSOrigs'];
if ((type(Stats.jumpHeightFor) == LUAOBFUSACTOR_DECRYPT_STR_0("\168\73\61\56\59\56\161\82", "\81\206\60\83\91\79")) and not origStore['jumpHeightFor']) then
	origStore['jumpHeightFor'] = Stats['jumpHeightFor'];
end
if ((type(Stats.cooldown) == LUAOBFUSACTOR_DECRYPT_STR_0("\72\190\222\113\59\202\66\170", "\196\46\203\176\18\79\163\45")) and not origStore['cooldown']) then
	origStore['cooldown'] = Stats['cooldown'];
end
if ((type(Stats.reach) == LUAOBFUSACTOR_DECRYPT_STR_0("\190\55\112\29\48\242\224\182", "\143\216\66\30\126\68\155")) and not origStore['reach']) then
	origStore['reach'] = Stats['reach'];
end
local origLighting = {[LUAOBFUSACTOR_DECRYPT_STR_0("\136\218\4\204\205\183\217\228\185\219", "\129\202\168\109\171\165\195\183")]=Lighting['Brightness'],[LUAOBFUSACTOR_DECRYPT_STR_0("\1\84\56\219\213\32\239\47\93", "\134\66\56\87\184\190\116")]=Lighting['ClockTime'],[LUAOBFUSACTOR_DECRYPT_STR_0("\27\61\6\185\24\231\18\61\61\53\6\172\10", "\85\92\81\105\219\121\139\65")]=Lighting['GlobalShadows'],[LUAOBFUSACTOR_DECRYPT_STR_0("\220\190\82\76\121\209\233", "\191\157\211\48\37\28")]=Lighting['Ambient'],[LUAOBFUSACTOR_DECRYPT_STR_0("\240\10\224\24\53\208\13\213\17\56\214\26\250\8", "\90\191\127\148\124")]=Lighting['OutdoorAmbient']};
local origShowHitboxes = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\75\143\33\0\80\142\58\21\119\159\43\4", "\119\24\231\78")) == true;
local origCameraFov = (Workspace['CurrentCamera'] and Workspace['CurrentCamera']['FieldOfView']) or 35.5;
local DEFAULT_STATE = {[LUAOBFUSACTOR_DECRYPT_STR_0("\131\56\177\69\236\76\16\155", "\113\226\77\197\42\188\32")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\55\23\250\160\59\26\219\163\63\4\230\188\62\19", "\213\90\118\148")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\90\58\160\87\78\80\7\176\78", "\45\59\78\212\54")]=3,[LUAOBFUSACTOR_DECRYPT_STR_0("\3\83\145\157\131\7\169\232", "\144\112\54\227\235\230\78\205")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\178\61\27\243\242\87\188\43\4\216\213\93", "\59\211\72\111\156\176")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\79\146\247\34\124\130\226\41\87", "\77\46\231\131")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\187\65\162\79\146\93\162\111\180", "\32\218\52\214")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\79\2\37\167\217\185\81\105\94\30\58\173", "\58\46\119\81\200\145\208\37")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\42\153\36\163\129\180\34\9\153\61\188", "\86\75\236\80\204\201\221")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\115\84\99\138\214\130\102\99\123\138\253\128", "\235\18\33\23\229\158")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\81\175\213\180\120\179\213\159\89\172\196", "\219\48\218\161")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\244\116\110\79\222\76\244\208\120\123\65\207\65\229\247\98", "\128\132\17\28\41\187\47")]=75,[LUAOBFUSACTOR_DECRYPT_STR_0("\21\39\8\63\114\15", "\61\97\82\102\90")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\187\47\167\64\244\71\27\12\168\1\165", "\105\204\78\203\43\167\55\126")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\178\171\47\21\32\20\194\84\161\156\34\18", "\49\197\202\67\126\115\100\167")]=28,[LUAOBFUSACTOR_DECRYPT_STR_0("\61\78\210\57\179\85\95\59\94\239\42\148", "\62\87\59\191\73\224\54")]=115,[LUAOBFUSACTOR_DECRYPT_STR_0("\228\13\245\197\227\13\237\199\215\1\238", "\169\135\98\154")]=85,[LUAOBFUSACTOR_DECRYPT_STR_0("\217\114\37\87\245\0\203\202\123\33\100\254\39", "\168\171\23\68\52\157\83")]=100,[LUAOBFUSACTOR_DECRYPT_STR_0("\245\100\225\162\4\47\142\248\120\225\180", "\231\148\17\149\205\69\77")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\129\169\211\242\118\249\139", "\159\224\199\167\155\55")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\228\251\51\197\223\250\40\208\248\235\57\193", "\178\151\147\92")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\142\252\64\62\34\94\127\136\244\79\38\29\94", "\26\236\157\44\82\114\44")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\41\33\192\73\62\6\192\95", "\59\74\78\181")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\35\222\76\117\165\32\195\72\83\183\32", "\211\69\177\58\58")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\177\234\111\195\232\199\162\224", "\171\215\133\25\149\137")]=45,[LUAOBFUSACTOR_DECRYPT_STR_0("\228\219\34\213\225", "\34\129\168\82\154\143\80\156")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\131\167\63\7\74\92\128\130\186\39", "\233\229\210\83\107\40\46")]=false};
local state = {};
for k, v in pairs(DEFAULT_STATE) do
	state[k] = v;
end
local ATTACK_MODES = {LUAOBFUSACTOR_DECRYPT_STR_0("\242\82\59\221\0", "\101\161\34\82\182"),LUAOBFUSACTOR_DECRYPT_STR_0("\220\4\73", "\78\136\109\57\158\187\130\226"),LUAOBFUSACTOR_DECRYPT_STR_0("\13\50\248\227\42\127\212\248\38", "\145\94\95\153")};
local SERVE_MODES = {LUAOBFUSACTOR_DECRYPT_STR_0("\206\217\21\219\74\190\243\202\84\230\75\165\235\200", "\215\157\173\116\181\46"),LUAOBFUSACTOR_DECRYPT_STR_0("\31\161\134\226\154\6\177\153\228\223", "\186\85\212\235\146")};
local currentSeg = nil;
local currentHeldBy = nil;
local predLandX = nil;
local predLandTime = nil;
local lastBallSegAt = 0;
local lastServeTossAt = 0;
local lastActionPressAt = 0;
local lastJumpPressAt = 0;
local lastAbilityAt = 0;
local lastReadyAt = 0;
local lastAfkPingAt = 0;
local aiHeldKeys = {[LUAOBFUSACTOR_DECRYPT_STR_0("\238\132\16\234", "\56\162\225\118\158\89\142")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\110\12\199\167\54", "\184\60\101\160\207\66")]=false};
local function getCharParts()
	local char = LocalPlayer['Character'];
	if not char then
		return nil, nil, nil;
	end
	return char, char:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\25\151\113\189\63\141\117\184\3\141\115\168\1\131\110\168", "\220\81\226\28")), char:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\59\192\143\250\228\200\26\209", "\167\115\181\226\155\138"));
end
local function getTeamDir()
	local t = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\214\39\230\81", "\166\130\66\135\60\27\17"));
	if (t and Config['Teams'] and Config['Teams'][t] and Config['Teams'][t]['Dir']) then
		return Config['Teams'][t]['Dir'], t;
	end
	return 1, LUAOBFUSACTOR_DECRYPT_STR_0("\108\69\195\112", "\80\36\42\174\21");
end
local function getCourtZ()
	return (MatchState and tonumber(MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\109\31\34\104\90\42", "\26\46\112\87")))) or 0;
end
local function getNextTouchNumber(teamName)
	if not MatchState then
		return 1;
	end
	local sameSide = (MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\141\44\190\119\183\140\76\176\188", "\212\217\67\203\20\223\223\37")) == teamName) and not MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\150\140\187\198\141\140\187\240\182\130\171\217", "\178\218\237\200"));
	if not sameSide then
		return 1;
	end
	return (tonumber(MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\130\186\243\211\190\150\233\197\184\161", "\176\214\213\134"))) or 0) + 1;
end
local function getBallNowTime()
	if (BallView and (type(BallView.Now) == LUAOBFUSACTOR_DECRYPT_STR_0("\242\184\184\215\188\95\86\250", "\57\148\205\214\180\200\54"))) then
		local ok, n = pcall(BallView.Now);
		restoreCap();
		if (ok and (type(n) == LUAOBFUSACTOR_DECRYPT_STR_0("\28\232\56\54\115\0", "\22\114\157\85\84"))) then
			return n;
		end
	end
	return Workspace:GetServerTimeNow();
end
local function getLiveBallPos()
	local anchor = Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\230\202\31\200\124\248\171\204\196\1", "\200\164\171\115\164\61\150"));
	if (anchor and anchor:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\156\245\16\64\179\191\230\23", "\227\222\148\99\37")) and (anchor['Position']['Y'] > -50)) then
		return anchor['Position'];
	end
	if (currentSeg and not currentSeg['static']) then
		local ok, p = pcall(BallMath.posAt, currentSeg, getBallNowTime());
		restoreCap();
		if (ok and (typeof(p) == LUAOBFUSACTOR_DECRYPT_STR_0("\5\87\81\226\246\33\1", "\153\83\50\50\150"))) then
			return Vector3.new(p.X, math.max(p.Y, Config['BALL_RADIUS'] or 1.2), getCourtZ());
		end
	end
	return nil;
end
local function setTouchMoveDir(worldDir)
	if not (Controls and (type(Controls.Touch) == LUAOBFUSACTOR_DECRYPT_STR_0("\73\119\113\16\118", "\45\61\22\19\124\19\203")) and (type(Controls['Touch'].Held) == LUAOBFUSACTOR_DECRYPT_STR_0("\213\19\15\249\7", "\217\161\114\109\149\98\16"))) then
		return;
	end
	local sign = (CourtView and tonumber(CourtView.Sign)) or 1;
	local screenDir = worldDir * sign;
	local wantRight = screenDir > 0;
	local wantLeft = screenDir < 0;
	if (aiHeldKeys['Right'] and not wantRight) then
		Controls['Touch']['Held']['Right'] = nil;
		aiHeldKeys['Right'] = false;
	elseif (wantRight and not aiHeldKeys['Right']) then
		Controls['Touch']['Held']['Right'] = true;
		aiHeldKeys['Right'] = true;
	end
	if (aiHeldKeys['Left'] and not wantLeft) then
		Controls['Touch']['Held']['Left'] = nil;
		aiHeldKeys['Left'] = false;
	elseif (wantLeft and not aiHeldKeys['Left']) then
		Controls['Touch']['Held']['Left'] = true;
		aiHeldKeys['Left'] = true;
	end
end
local function releaseAiMovement()
	setTouchMoveDir(0);
end
local function safeTouchPress(bindList)
	if (Controls and (type(Controls.TouchPress) == LUAOBFUSACTOR_DECRYPT_STR_0("\20\53\54\127\168\125\29\46", "\20\114\64\88\28\220"))) then
		withGameCap(Controls.TouchPress, bindList);
	end
end
local function safeTouchSet(actionName)
	if (Controls and (type(Controls.TouchPress) == LUAOBFUSACTOR_DECRYPT_STR_0("\55\20\220\183\236\217\178\63", "\221\81\97\178\212\152\176")) and (type(Controls.TouchRelease) == LUAOBFUSACTOR_DECRYPT_STR_0("\203\242\19\248\14\196\232\19", "\122\173\135\125\155"))) then
		withGameCap(Controls.TouchPress, {actionName});
		task.delay(0.05, function()
			withGameCap(Controls.TouchRelease, {actionName});
		end);
	end
end
local function isUserHoldingMove()
	local binds = Controls and Controls['Binds'];
	local lKey = (binds and binds['Left'] and Enum['KeyCode'][binds['Left']]) or Enum['KeyCode']['A'];
	local rKey = (binds and binds['Right'] and Enum['KeyCode'][binds['Right']]) or Enum['KeyCode']['D'];
	return UserInputService:IsKeyDown(lKey) or UserInputService:IsKeyDown(rKey);
end
local function extractLandX(val)
	if ((typeof(val) == LUAOBFUSACTOR_DECRYPT_STR_0("\178\196\3\173\48\35\155", "\168\228\161\96\217\95\81")) or (typeof(val) == LUAOBFUSACTOR_DECRYPT_STR_0("\237\212\45\72\32\69\137", "\55\187\177\78\60\79"))) then
		return val['X'];
	elseif (type(val) == LUAOBFUSACTOR_DECRYPT_STR_0("\35\219\82\233\67\221", "\224\77\174\63\139\38\175")) then
		return val;
	end
	return nil;
end
local function updateBallPrediction()
	if (not currentSeg or currentSeg['static'] or currentHeldBy) then
		predLandX = nil;
		predLandTime = nil;
		return;
	end
	local ok, lPos, lt = pcall(BallMath.predictLanding, currentSeg, getBallNowTime());
	restoreCap();
	local lx = (ok and extractLandX(lPos)) or nil;
	if lx then
		predLandX = lx;
		predLandTime = tonumber(lt);
	else
		predLandX = nil;
		predLandTime = nil;
	end
end
local function computeActionDistNorm(actionName, rootPos, ballPos, facing, keyDir)
	local nextTouch = getNextTouchNumber(LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\176\68\89\35", "\78\228\33\56")));
	local lastAct = (MatchState and MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\226\127\161\23\164\205\106\187\12\139", "\229\174\30\210\99"))) or nil;
	local def = (Config['ActionDef'] and Config.ActionDef(actionName, nextTouch, lastAct)) or (Config['Actions'] and Config['Actions'][actionName]);
	local shift = (Config['TiltShift'] and Config.TiltShift(actionName, keyDir or 0, false)) or 0;
	restoreCap();
	if not (def and def['Radius'] and def['Offset']) then
		return math['huge'];
	end
	local cx = rootPos['X'] + (def['Offset']['X'] * facing) + shift;
	local cy = (def['FloorY'] and ((Config['FLOOR_Y'] or 0) + def['FloorY'])) or (rootPos['Y'] + def['Offset']['Y']);
	local cyAdj = cy - (def['ReachDrop'] or 0);
	local okR, d = pcall(Stats.reachDistance, def, 1, ballPos['X'] - cx, ballPos['Y'] - cyAdj, facing);
	restoreCap();
	if (okR and (type(d) == LUAOBFUSACTOR_DECRYPT_STR_0("\21\248\139\83\232\47", "\89\123\141\230\49\141\93"))) then
		return d;
	end
	return math['huge'];
end
if canWriteTable(Stats) then
	if origStore['jumpHeightFor'] then
		Stats.jumpHeightFor = function(statVal)
			local base = origStore.jumpHeightFor(statVal);
			if (hub:IsRunning() and state['tuneOn']) then
				return base * math.clamp((tonumber(state.jumpScalePct) or 100) / 100, 0.8, 2.5);
			end
			return base;
		end;
	end
	if origStore['cooldown'] then
		Stats.cooldown = function(statsTbl, baseCd)
			local res = origStore.cooldown(statsTbl, baseCd);
			if (hub:IsRunning() and state['tuneOn']) then
				return res * math.clamp((tonumber(state.cooldownPct) or 100) / 100, 0.4, 1.2);
			end
			return res;
		end;
	end
	if origStore['reach'] then
		Stats.reach = function(mult)
			local res = origStore.reach(mult);
			if (hub:IsRunning() and state['tuneOn']) then
				return res * math.clamp((tonumber(state.reachScalePct) or 100) / 100, 0.9, 1.8);
			end
			return res;
		end;
	end
end
local predFolder = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\213\126\250\8\21\88", "\42\147\17\150\108\112"));
predFolder['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\44\175\40\114\233\241\57\149\29\109\226\236\6\165\57\112\245", "\136\111\198\77\31\135");
predFolder['Parent'] = Workspace;
local landRing = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\50\8\181\66", "\201\98\105\199\54\221\132\119"));
landRing['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\137\30\134\37\46\52\162\189\5\141\38\48\60\162\190", "\204\217\108\227\65\98\85");
landRing['Shape'] = Enum['PartType']['Cylinder'];
landRing['Anchored'] = true;
landRing['CanCollide'] = false;
landRing['CanQuery'] = false;
landRing['CanTouch'] = false;
landRing['CastShadow'] = false;
landRing['Material'] = Enum['Material']['Neon'];
landRing['Color'] = Color3.fromRGB(95, 225, 255);
landRing['Transparency'] = 0.25;
landRing['Size'] = Vector3.new(0.18, 4.2, 4.2);
landRing['CFrame'] = CFrame.new(0, -500, 0) * CFrame.Angles(0, 0, math['pi'] * 0.5);
landRing['Parent'] = predFolder;
local arcDots = {};
for i = 1, 14 do
	local d = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\110\194\231\241", "\160\62\163\149\133\76"));
	d['Shape'] = Enum['PartType']['Ball'];
	d['Anchored'] = true;
	d['CanCollide'] = false;
	d['CanQuery'] = false;
	d['CanTouch'] = false;
	d['CastShadow'] = false;
	d['Material'] = Enum['Material']['Neon'];
	d['Color'] = Color3.fromRGB(165, 210, 255);
	d['Transparency'] = 0.35;
	d['Size'] = Vector3.new(0.45, 0.45, 0.45);
	d['CFrame'] = CFrame.new(0, -500, 0);
	d['Parent'] = predFolder;
	arcDots[i] = d;
end
local function hidePredictorParts()
	landRing['CFrame'] = CFrame.new(0, -500, 0) * CFrame.Angles(0, 0, math['pi'] * 0.5);
	for i = 1, #arcDots do
		arcDots[i]['CFrame'] = CFrame.new(0, -500, 0);
	end
end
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
local oldPillGui = (LocalPlayer:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\230\172\12\54\198\196\135\24\38", "\163\182\192\109\79")) and LocalPlayer:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\4\42\1\217\240\38\1\21\201", "\149\84\70\96\160")):FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\27\15\8\224\54\31\59\222\12\3\1\232\53\3\25\255\33\33\24\228", "\141\88\102\109"))) or nil;
if oldPillGui then
	pcall(function()
		oldPillGui:Destroy();
	end);
end
local pillGui = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\128\80\216\117\31\51\114\212\186", "\161\211\51\170\16\122\93\53"));
pillGui['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\216\167\183\37\245\183\132\27\207\171\190\45\246\171\166\58\226\137\167\33", "\72\155\206\210");
pillGui['ResetOnSpawn'] = false;
pillGui['IgnoreGuiInset'] = true;
pillGui['DisplayOrder'] = 100;
pillGui['Parent'] = LocalPlayer:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\118\118\85\23\54\84\93\65\7", "\83\38\26\52\110")) or LocalPlayer:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\104\27\38\95\93\5\0\83\81", "\38\56\119\71"), 5);
local hudPill = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\213\253\89\219\32", "\54\147\143\56\182\69"));
hudPill['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\245\136\250\68\209\207\183\204\125\218\218\132\242\76\203\196\152", "\191\182\225\159\41");
hudPill['Size'] = UDim2.fromOffset(480, 30);
hudPill['AnchorPoint'] = Vector2.new(0.5, 1);
hudPill['Position'] = UDim2.new(0.5, 0, 1, -18);
hudPill['BackgroundColor3'] = Color3.fromRGB(12, 14, 20);
hudPill['BackgroundTransparency'] = 0.14;
hudPill['BorderSizePixel'] = 0;
hudPill['Active'] = false;
hudPill['Visible'] = false;
hudPill['ZIndex'] = 20;
hudPill['Parent'] = pillGui;
Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\30\59\11\90\153\137\199\57", "\162\75\114\72\53\235\231"), hudPill)['CornerRadius'] = UDim.new(0, 8);
local pillStroke = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\185\21\119\246\65\13\135\57", "\98\236\92\36\130\51"));
pillStroke['Color'] = Color3.fromRGB(58, 72, 104);
pillStroke['Thickness'] = 1;
pillStroke['Parent'] = hudPill;
local pillLabel = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\144\28\20\174\105\169\183\53\168", "\80\196\121\108\218\37\200\213"));
pillLabel['Size'] = UDim2.new(1, -16, 1, 0);
pillLabel['Position'] = UDim2.fromOffset(8, 0);
pillLabel['BackgroundTransparency'] = 1;
pillLabel['Active'] = false;
pillLabel['Font'] = Enum['Font']['Code'];
pillLabel['TextSize'] = 12;
pillLabel['TextColor3'] = Color3.fromRGB(228, 234, 248);
pillLabel['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\35\92\55\77\127\78\163\36\95\39", "\234\96\19\98\31\43\110");
pillLabel['ZIndex'] = 21;
pillLabel['Parent'] = hudPill;
if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\36\30\94\203\159\102\138\18\26", "\235\102\127\50\167\204\18"))) then
	hub:TrackConn(Remotes['BallState']['OnClientEvent']:Connect(function(seg, heldBy)
		currentSeg = seg;
		currentHeldBy = heldBy;
		lastBallSegAt = os.clock();
		updateBallPrediction();
	end));
end
local CONFIG_SLOTS = {LUAOBFUSACTOR_DECRYPT_STR_0("\116\164\243\34\81\34\68", "\78\48\193\149\67\36"),LUAOBFUSACTOR_DECRYPT_STR_0("\28\27\135\17\85\112\81\192\42\64\62\21\133\28", "\33\80\126\224\120"),LUAOBFUSACTOR_DECRYPT_STR_0("\222\169\4\193\28\163\232\37\197\78\225", "\60\140\200\99\164"),LUAOBFUSACTOR_DECRYPT_STR_0("\179\230\5\47\172\142\250\3", "\194\231\148\100\70"),LUAOBFUSACTOR_DECRYPT_STR_0("\117\64\206\183\182\157", "\168\38\44\161\195\150")};
local CONFIG_KEYS = {LUAOBFUSACTOR_DECRYPT_STR_0("\132\249\132\119\37\228\162", "\118\224\156\226\22\80\136\214"),LUAOBFUSACTOR_DECRYPT_STR_0("\78\235\94\137\86", "\224\34\142\57"),LUAOBFUSACTOR_DECRYPT_STR_0("\204\166\194\216", "\110\190\199\165\189\19\145\61"),LUAOBFUSACTOR_DECRYPT_STR_0("\206\249\118\225\133\206\212\236", "\167\186\139\23\136\235"),LUAOBFUSACTOR_DECRYPT_STR_0("\9\185\135\25\79", "\109\122\213\232")};
local CONFIG_FOLDER = LUAOBFUSACTOR_DECRYPT_STR_0("\237\254\167\61\224\238\157\51\225\249\164\57\233\228", "\80\142\151\194");
local hasWriteFile = type(writefile) == LUAOBFUSACTOR_DECRYPT_STR_0("\5\211\121\79\23\207\120\66", "\44\99\166\23");
local hasReadFile = type(readfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\122\226\39\53\39\173\115\249", "\196\28\151\73\86\83");
local hasIsFile = type(isfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\245\22\39\19\150\81\23\120", "\22\147\99\73\112\226\56\120");
local hasDelFile = type(delfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\190\96\236\246\153\177\122\236", "\237\216\21\130\149");
local hasMakeDir = type(makefolder) == LUAOBFUSACTOR_DECRYPT_STR_0("\132\91\81\92\164\192\81\140", "\62\226\46\63\63\208\169");
local hasIsDir = type(isfolder) == LUAOBFUSACTOR_DECRYPT_STR_0("\227\12\91\128\11\4\32\80", "\62\133\121\53\227\127\109\79");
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
	local key = CONFIG_KEYS[slotIdx] or LUAOBFUSACTOR_DECRYPT_STR_0("\20\17\52\244\195\162\182", "\194\112\116\82\149\182\206");
	if useSubFolder then
		return CONFIG_FOLDER .. LUAOBFUSACTOR_DECRYPT_STR_0("\118\190\95\17\196\231\29\46\161\92\29\255", "\110\89\200\44\120\160\130") .. key .. LUAOBFUSACTOR_DECRYPT_STR_0("\229\201\88\73\77", "\45\203\163\43\38\35\42\91");
	end
	return LUAOBFUSACTOR_DECRYPT_STR_0("\209\140\217\46\137\176\107\196\150\227", "\52\178\229\188\67\231\201") .. key .. LUAOBFUSACTOR_DECRYPT_STR_0("\111\75\67\11\249", "\67\65\33\48\100\151\60");
end
local function getMetaPath()
	if useSubFolder then
		return CONFIG_FOLDER .. LUAOBFUSACTOR_DECRYPT_STR_0("\144\241\189\209\247\218\244\185\209\227\218\216\163\221\231\222\169\164\203\252\209", "\147\191\135\206\184");
	end
	return LUAOBFUSACTOR_DECRYPT_STR_0("\135\33\163\204\214\74\141\146\59\153\204\221\71\179\202\34\181\206\214", "\210\228\72\198\161\184\51");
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
		return ok and (type(body) == LUAOBFUSACTOR_DECRYPT_STR_0("\37\93\225\25\125\201", "\174\86\41\147\112\19")) and (#body > 0);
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
		return HttpService:JSONEncode({[LUAOBFUSACTOR_DECRYPT_STR_0("\72\12\130\31\12\11\9", "\203\59\96\237\107\69\111\113")]=cfgSlotIdx,[LUAOBFUSACTOR_DECRYPT_STR_0("\37\3\184\238\29\255\214\32", "\183\68\118\204\129\81\144")]=cfgAutoLoad});
	end);
	if (okEnc and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\29\185\98\237\5\133", "\226\110\205\16\132\107"))) then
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
	if not (okR and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\248\215\242\208\79\236", "\33\139\163\128\185")) and (#raw > 0)) then
		return;
	end
	local okD, data = pcall(function()
		return HttpService:JSONDecode(raw);
	end);
	if (okD and (type(data) == LUAOBFUSACTOR_DECRYPT_STR_0("\67\89\6\210\82", "\190\55\56\100"))) then
		if (type(data.slotIdx) == LUAOBFUSACTOR_DECRYPT_STR_0("\88\186\49\28\22\241", "\147\54\207\92\126\115\131")) then
			cfgSlotIdx = math.clamp(math.floor(data.slotIdx), 1, #CONFIG_SLOTS);
		end
		if (type(data.autoLoad) == LUAOBFUSACTOR_DECRYPT_STR_0("\15\62\58\113\8\127\3", "\30\109\81\85\29\109")) then
			cfgAutoLoad = data['autoLoad'];
		end
	end
end
local function syncAllUiFromState()
	for key, card in pairs(cardHandles) do
		if (card and (type(card.SetState) == LUAOBFUSACTOR_DECRYPT_STR_0("\249\100\90\181\34\215\243\241", "\156\159\17\52\214\86\190")) and (type(state[key]) == LUAOBFUSACTOR_DECRYPT_STR_0("\172\224\178\176\171\238\179", "\220\206\143\221"))) then
			pcall(function()
				card:SetState(state[key]);
			end);
		end
	end
	for key, ctrl in pairs(uiHandles) do
		if (ctrl and (type(ctrl.Set) == LUAOBFUSACTOR_DECRYPT_STR_0("\128\104\35\20\204\197\221\136", "\178\230\29\77\119\184\172")) and (state[key] ~= nil)) then
			pcall(ctrl.Set, state[key]);
		end
	end
	if not state['autoPlay'] then
		releaseAiMovement();
	end
	if not state['ballPredictor'] then
		hidePredictorParts();
	end
	if not state['courtHud'] then
		hudPill['Visible'] = false;
	end
	if not state['espOn'] then
		clearEsp();
	end
	LocalPlayer:SetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\198\182\5\12\95\241\225\188\5\3\114\235", "\152\149\222\106\123\23"), state['showHitboxes'] == true);
	applyFullbright(state.fullbright);
end
local function saveConfig(slotIdx)
	if not hasWriteFile then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\251\21\182\86\187\220\48\247\74\185\220\36\250\70\245\149\40\249\3\162\207\47\226\70\179\212\42\243\10", "\213\189\70\150\35"));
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
	if not (okEnc and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\92\65\102\1\65\82", "\104\47\53\20"))) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\144\77\151\25\252\9\162\69\141\25\184\85\227\102\178\51\146\79\166\94\147\19\174", "\111\195\44\225\124\220"));
		return false;
	end
	local okW, wErr = pcall(writefile, getConfigPath(idx), raw);
	if not okW then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\235\71\22\118\235\173\217\79\12\118\175\241\152", "\203\184\38\96\19\203") .. tostring(wErr));
		return false;
	end
	saveMeta();
	setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\10\114\111\68\202\99\51", "\174\89\19\25\33") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\11\23\84\79\226\139\31", "\107\79\114\50\46\151\231")));
	return true;
end
local function loadConfig(slotIdx, silentIfMissing)
	if not hasReadFile then
		if not silentIfMissing then
			setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\31\149\245\60\132\56\161\193\48\170\180\43\134\60\247\136\55\169\245\59\143\56\179\198\48\170\176\96", "\160\89\198\213\73\234\89\215"));
		end
		return false;
	end
	local idx = slotIdx or cfgSlotIdx;
	local path = getConfigPath(idx);
	if not fsFileExists(path) then
		if not silentIfMissing then
			setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\109\124\164\234\220\8\98\184\241\209\18\49", "\165\40\17\212\158") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\193\220\14\50\51\233\205", "\70\133\185\104\83")));
		end
		return false;
	end
	local okR, raw = pcall(readfile, path);
	if not (okR and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\23\81\86\35\199\3", "\169\100\37\36\74")) and (#raw > 0)) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\44\136\163\84\64\129\163\89\12\130\166\10\64\146\172\66\5\134\166\81\2\139\167\16\6\142\174\85", "\48\96\231\194"));
		return false;
	end
	local okD, parsed = pcall(function()
		return HttpService:JSONDecode(raw);
	end);
	if not (okD and (type(parsed) == LUAOBFUSACTOR_DECRYPT_STR_0("\220\91\12\33\28", "\227\168\58\110\77\121\184\207"))) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\87\51\190\68\241\221\112\172\119\57\187\26\241\210\127\179\122\48\182\68\241\241\66\138\85", "\197\27\92\223\32\209\187\17"));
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
	setCfgStatus(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\47\80\194\255\6\91\153\187\70\76\131\179\70\91\131\240\6\70\208\178", "\155\99\63\163"), CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\166\212\167\140\172\136\150", "\228\226\177\193\237\217"), applied));
	return true;
end
local function resetConfigToDefaults()
	for k, v in pairs(DEFAULT_STATE) do
		state[k] = v;
	end
	syncAllUiFromState();
	setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\6\181\48\227\32\240\55\233\116\180\38\224\53\165\47\242\39", "\134\84\208\67"));
end
local function deleteConfig(slotIdx)
	local idx = slotIdx or cfgSlotIdx;
	local path = getConfigPath(idx);
	if not fsFileExists(path) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\61\163\146\84\26\162\129\28\7\163\198\88\22\160\131\72\22\246\198", "\60\115\204\230") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\195\63\237\113\242\54\255", "\16\135\90\139")));
		return;
	end
	if hasDelFile then
		local ok = pcall(delfile, path);
		setCfgStatus((ok and (LUAOBFUSACTOR_DECRYPT_STR_0("\112\113\10\54\90\81\124\14\52", "\24\52\20\102\83\46\52") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\224\42\39\37\26\200\59", "\111\164\79\65\68")))) or LUAOBFUSACTOR_DECRYPT_STR_0("\226\220\143\219\58\239\134\223\130\215\34\239\194", "\138\166\185\227\190\78"));
	elseif hasWriteFile then
		pcall(writefile, path, LUAOBFUSACTOR_DECRYPT_STR_0("\208\105", "\121\171\20\165\87\50\67"));
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\229\52\188\55\171\7\194\98\249", "\98\166\88\217\86\217") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\210\243\127\0\147\208\226", "\188\150\150\25\97\230")));
	end
end
loadMeta();
local tabAuto = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\251\156\75\13\76\221\214\136\70", "\141\186\233\63\98\108"), "A");
local tabTune = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\220\229\58\179\40\244\228\56\246\99\177\223\56\191\41", "\69\145\138\76\214"), "M");
local tabVisual = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\70\198\154\156\190\26\99\143\207\201\154\37\64", "\118\16\175\233\233\223"), "V");
local tabConfig = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\168\139\59\189\231\140", "\29\235\228\85\219\142\235"), "C");
local botCard = hub:CreateModuleCard(tabAuto, {[LUAOBFUSACTOR_DECRYPT_STR_0("\19\213\183\216", "\50\93\180\218\189\23\46\71")]=LUAOBFUSACTOR_DECRYPT_STR_0("\255\141\27\109\81\200\71\158\148\87\77\93\156\106\209\176", "\40\190\196\59\44\36\188"),[LUAOBFUSACTOR_DECRYPT_STR_0("\24\64\207\183", "\109\92\37\188\212\154\29")]=LUAOBFUSACTOR_DECRYPT_STR_0("\37\250\176\204\113\78\22\238\167\200\34\26\6\238\168\207\125\26\23\234\182\213\52\73\72\175\180\194\34\73\1\252\232\131\59\79\9\255\183\131\119\26\23\255\173\200\52\73\75\237\168\204\50\81\23\175\167\207\52\91\10\227\189\131\39\83\5\175\170\194\37\83\18\234\228\224\62\84\16\253\171\207\34", "\58\100\143\196\163\81"),[LUAOBFUSACTOR_DECRYPT_STR_0("\50\67\48\144\43\72\241\27\9", "\110\122\34\67\195\95\41\133")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\80\169\75\75\216\113\180\95", "\182\21\209\59\42")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\158\89\204\9\40\191\187\120\203", "\222\215\55\165\125\65")]=state['autoPlay'],[LUAOBFUSACTOR_DECRYPT_STR_0("\5\223\207\14\251\192\225\121\56\208\210\15\225", "\42\76\177\166\122\146\161\141")]=LUAOBFUSACTOR_DECRYPT_STR_0("\140\142\9\203\57\106\229\185\17\207\119\114\167\147", "\22\197\234\101\174\25"),[LUAOBFUSACTOR_DECRYPT_STR_0("\2\58\134\212\119\161\208\131\41", "\230\77\84\197\188\22\207\183")]=function(v)
	state['autoPlay'] = v;
	if not v then
		releaseAiMovement();
	end
end});
cardHandles['autoPlay'] = botCard;
uiHandles['manualOverride'] = botCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\201\21\211\239\137\225\209\28\185\35\206\245\128\164\176\29\246\24\194\245\130\166\176\20\182\48", "\85\153\116\166\156\236\193\144"), state.manualOverride, function(v)
	state['manualOverride'] = v;
end);
uiHandles['attackIdx'] = botCard:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\133\233\95\243\197\20\176\225\78\184\164\51\176\249\65\182", "\96\196\128\45\211\132"), ATTACK_MODES, state.attackIdx, function(idx)
	state['attackIdx'] = idx;
end);
uiHandles['serveIdx'] = botCard:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\20\152\111\80\146\156\177\202\35\136\59\107\203\191\177", "\184\85\237\27\63\178\207\212"), SERVE_MODES, state.serveIdx, function(idx)
	state['serveIdx'] = idx;
end);
uiHandles['autoBlockDef'] = botCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\41\76\29\80\72\119\12\75\72\123\5\80\11\82\73\123\13\95\12\81\27\92", "\63\104\57\105"), state.autoBlockDef, function(v)
	state['autoBlockDef'] = v;
end);
uiHandles['autoReady'] = botCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\42\146\176\75\75\181\161\69\15\158\228\102\14\147\179\65\14\137\228\105\10\147\167\76\14\148", "\36\107\231\196"), state.autoReady, function(v)
	state['autoReady'] = v;
end);
local hitCard = hub:CreateModuleCard(tabAuto, {[LUAOBFUSACTOR_DECRYPT_STR_0("\115\180\175\130", "\231\61\213\194")]=LUAOBFUSACTOR_DECRYPT_STR_0("\57\168\47\117\12\174\41\51\40\184\41\124\68\133\52\103\29\168\47\51\65\128\60\125\28\172\49\51\40\190\46\122\26\185\116", "\19\105\205\93"),[LUAOBFUSACTOR_DECRYPT_STR_0("\141\13\205\130", "\95\201\104\190\225")]=LUAOBFUSACTOR_DECRYPT_STR_0("\142\222\213\193\239\223\211\199\168\204\196\220\188\139\242\222\166\192\196\130\239\251\192\221\188\135\129\234\166\221\196\130\239\202\207\202\239\233\205\193\172\192\129\207\187\139\206\222\187\194\204\207\163\139\201\199\187\201\206\214\239\223\200\195\166\197\198\142\184\195\200\194\170\139\216\193\186\139\204\193\185\206", "\174\207\171\161"),[LUAOBFUSACTOR_DECRYPT_STR_0("\197\255\30\192\236\214\249\235\30", "\183\141\158\109\147\152")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\9\17\246\13\34\13\227\8", "\108\76\105\134")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\194\203\184\245\199\234\201\158\239", "\174\139\165\209\129")]=state['autoHitOn'],[LUAOBFUSACTOR_DECRYPT_STR_0("\138\189\235\213\207\2\124\75\183\178\246\212\213", "\24\195\211\130\161\166\99\16")]=LUAOBFUSACTOR_DECRYPT_STR_0("\103\17\228\41\87", "\118\38\99\137\76\51"),[LUAOBFUSACTOR_DECRYPT_STR_0("\210\40\38\26\8\46\250\35\1", "\64\157\70\101\114\105")]=function(v)
	state['autoHitOn'] = v;
end});
cardHandles['autoHitOn'] = hitCard;
uiHandles['autoHitSpike'] = hitCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\97\189\179\236\80\112\173\181\229\21\67\188\231\208\0\73\163\162\163\95\0\156\174\243", "\112\32\200\199\131"), state.autoHitSpike, function(v)
	state['autoHitSpike'] = v;
end);
uiHandles['autoHitBump'] = hitCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\13\69\72\183\131\137\55\33\64\28\247\131\153\39\47\85\85\174\198\235\106\28\81\79\171\138", "\66\76\48\60\216\163\203"), state.autoHitBump, function(v)
	state['autoHitBump'] = v;
end);
uiHandles['autoHitBlock'] = hitCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\155\147\109\252\31\224\33\174\198\91\255\80\205\47", "\68\218\230\25\147\63\174"), state.autoHitBlock, function(v)
	state['autoHitBlock'] = v;
end);
uiHandles['autoHitDive'] = hitCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\140\63\71\67\246\137\35\69\73\246\158\43\69\73\246\229\6\92\91\246\143\43\95\64\255", "\214\205\74\51\44"), state.autoHitDive, function(v)
	state['autoHitDive'] = v;
end);
uiHandles['perfectTightness'] = hitCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\210\69\246\254\120\226\12\214\245\122\243\66\229\188\67\242\94\231\239\127\245\64\230\188\63\191\5", "\23\154\44\130\156"), 35, 100, state.perfectTightness, function(v)
	state['perfectTightness'] = v;
end);
local tuneCard = hub:CreateModuleCard(tabTune, {[LUAOBFUSACTOR_DECRYPT_STR_0("\63\167\160\171", "\115\113\198\205\206\86")]=LUAOBFUSACTOR_DECRYPT_STR_0("\169\88\232\95\137\82\240\78\196\17\190\105\144\86\234\26\169\88\250\83\130\94\251\72\151", "\58\228\55\158"),[LUAOBFUSACTOR_DECRYPT_STR_0("\144\140\195\45", "\85\212\233\176\78\92\205")]=LUAOBFUSACTOR_DECRYPT_STR_0("\105\84\129\231\68\76\200\213\75\84\131\209\90\93\141\230\6\24\162\247\71\72\160\231\67\95\128\246\6\24\169\225\94\81\135\236\10\106\141\225\69\78\141\240\83\24\206\162\98\81\156\224\69\64\200\212\67\75\157\227\70\24\186\231\75\91\128\162\94\77\134\235\68\95", "\130\42\56\232"),[LUAOBFUSACTOR_DECRYPT_STR_0("\194\180\55\208\84\62\254\160\55", "\95\138\213\68\131\32")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\15\48\177\66\120\46\45\165", "\22\74\72\193\35")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\5\119\237\76\37\120\232\119\34", "\56\76\25\132")]=state['tuneOn'],[LUAOBFUSACTOR_DECRYPT_STR_0("\119\207\162\50\198\95\205\152\50\206\74\212\184", "\175\62\161\203\70")]=LUAOBFUSACTOR_DECRYPT_STR_0("\15\201\204\16\62\124\238\215\18\33\47", "\85\92\189\163\115"),[LUAOBFUSACTOR_DECRYPT_STR_0("\6\162\19\48\40\162\55\61\45", "\88\73\204\80")]=function(v)
	state['tuneOn'] = v;
	if not v then
		local _, _, hum = getCharParts();
		if hum then
			local st = (Stats['walkSpeed'] and pcall(Stats.walkSpeed, {[LUAOBFUSACTOR_DECRYPT_STR_0("\29\147\21\67\45", "\186\78\227\112\38\73")]=1}) and 21) or 21.88;
			hum['WalkSpeed'] = st;
		end
	end
end});
cardHandles['tuneOn'] = tuneCard;
uiHandles['walkSpeedOn'] = tuneCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\211\65\248\71\65\115\248\82\189\98\82\118\247\100\237\80\86\126", "\26\156\55\157\53\51"), state.walkSpeedOn, function(v)
	state['walkSpeedOn'] = v;
end);
uiHandles['walkSpeedVal'] = tuneCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\187\217\26\210\139\64\137\221\18\153\240\67\152\205\18\202\247\67\197", "\48\236\184\118\185\216"), 18, 65, state.walkSpeedVal, function(v)
	state['walkSpeedVal'] = v;
end);
uiHandles['jumpScalePct'] = tuneCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\207\168\90\32\143\28\224\180\80\56\219\116\214\190\86\60\202\116\173\248\30", "\84\133\221\55\80\175"), 100, 220, state.jumpScalePct, function(v)
	state['jumpScalePct'] = v;
end);
uiHandles['cooldownPct'] = tuneCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\156\228\48\175\200\82\253\196\43\169\203\88\178\240\42\230\143\25\244", "\60\221\135\68\198\167"), 45, 100, state.cooldownPct, function(v)
	state['cooldownPct'] = v;
end);
uiHandles['reachScalePct'] = tuneCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\198\180\236\129\77\193\174\139\241\144\87\216\226\253\203\128\67\213\235\253\176\198\11", "\185\142\221\152\227\34"), 100, 160, state.reachScalePct, function(v)
	state['reachScalePct'] = v;
end);
local utilCard = hub:CreateModuleCard(tabTune, {[LUAOBFUSACTOR_DECRYPT_STR_0("\118\196\90\255", "\151\56\165\55\154\35\83")]=LUAOBFUSACTOR_DECRYPT_STR_0("\129\65\12\226\169\87\12\235\179\15\69\218\178\66\12\224\169\77\2\174\230\3\49\251\180\76\23\231\161\79", "\142\192\35\101"),[LUAOBFUSACTOR_DECRYPT_STR_0("\242\112\58\160", "\118\182\21\73\195\135\236\204")]=LUAOBFUSACTOR_DECRYPT_STR_0("\41\41\14\79\68\25\239\1\59\29\69\22\30\189\13\45\15\73\20\29\248\12\124\27\66\13\1\244\28\37\90\73\10\77\239\9\48\22\73\1\30\177\72\29\20\84\13\64\220\46\23\86\0\48\31\252\1\50\19\78\3\77\187\72\8\15\84\11\31\244\9\48\90\83\12\2\239\28\63\15\84\23", "\157\104\92\122\32\100\109"),[LUAOBFUSACTOR_DECRYPT_STR_0("\139\167\220\249\42\46\153\168\171", "\203\195\198\175\170\93\71\237")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\6\74\45\230\69\16\232\59\88", "\156\78\43\94\181\49\113")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\87\240\212\162\5\71\124\118", "\25\18\136\164\195\107\35")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\193\35\160\91\123\189\205\139\252\44\189\90\97", "\216\136\77\201\47\18\220\161")]=LUAOBFUSACTOR_DECRYPT_STR_0("\31\233\42\222\17", "\226\77\140\75\186\104\188")});
uiHandles['autoAbility'] = utilCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\152\219\196\48\15\141\220\217\56\72\188\220\144\30\77\176\194\217\43\86\249\199\222\127\125\184\194\220\38", "\47\217\174\176\95"), state.autoAbility, function(v)
	state['autoAbility'] = v;
end);
uiHandles['antiAfk'] = utilCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\153\211\98\11\255\117\94\13\248\149\90\7\164\81\116\7\187\201\127\20\187\64\97\102\243\157\64\11\160\64\109\39\180\232\101\7\160\29", "\70\216\189\22\98\210\52\24"), state.antiAfk, function(v)
	state['antiAfk'] = v;
end);
utilCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\233\207\162\144\221\154\235\177\134\218\212\214\173\128\147\248\222\175\139\147\244\208\180", "\179\186\191\195\231"), LUAOBFUSACTOR_DECRYPT_STR_0("\219\62\20\232", "\132\153\95\120"), function()
	if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\133\160\15\36\249\211\174\182", "\192\209\210\110\77\151\186"))) then
		pcall(function()
			Remotes['Training']:FireServer(LUAOBFUSACTOR_DECRYPT_STR_0("\194\2\46\229", "\164\128\99\66\137\159"));
		end);
		pcall(function()
			Remotes['Training']:FireServer(LUAOBFUSACTOR_DECRYPT_STR_0("\51\140\251\168\5", "\222\96\233\137"));
		end);
	end
end);
utilCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\156\189\179\26\154\179\191\249\150\191\22\156\179\196\171\178\174\17\129\253\247\249\158\168\27\141", "\144\217\211\199\127\232\147"), LUAOBFUSACTOR_DECRYPT_STR_0("\204\32\57\47\217\64\66\112\234\46\55\38", "\36\152\79\94\72\181\37\98"), function()
	if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\227\202\70\54\217\209\73\56", "\95\183\184\39"))) then
		local inTrain = MatchState and (MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\152\48\227\35", "\98\213\95\135\70\52\224")) == LUAOBFUSACTOR_DECRYPT_STR_0("\202\177\200\126\90\247\173\206", "\52\158\195\169\23"));
		pcall(function()
			Remotes['Training']:FireServer((inTrain and LUAOBFUSACTOR_DECRYPT_STR_0("\95\164\59\96", "\235\26\220\82\20\230\85\27")) or LUAOBFUSACTOR_DECRYPT_STR_0("\187\181\232\208\96", "\20\232\193\137\162"));
		end);
	end
end);
utilCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\17\212\204\182\167\175\2\99\48\218\203\178\167\184\2\101\45\205\204\167\235", "\17\66\191\165\198\135\236\119"), LUAOBFUSACTOR_DECRYPT_STR_0("\60\164\167\3\191\220\249\197", "\177\111\207\206\115\159\136\140"), function()
	if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\49\156\4\27\198\70\94\9", "\63\101\233\112\116\180\47"))) then
		pcall(function()
			Remotes['Tutorial']:FireServer(LUAOBFUSACTOR_DECRYPT_STR_0("\240\48\228\2", "\86\163\91\141\114\152"));
		end);
	end
end);
utilCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\117\2\102\118\122\97\14\117\119\35\19\56\125\116\52\82\7", "\90\51\107\20\19"), LUAOBFUSACTOR_DECRYPT_STR_0("\191\245\132\235\36", "\93\237\144\229\143"), function()
	if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\39\243\241\29\18", "\38\117\150\144\121\107"))) then
		pcall(function()
			Remotes['Ready']:FireServer(nil);
		end);
	end
end);
local visCard = hub:CreateModuleCard(tabVisual, {[LUAOBFUSACTOR_DECRYPT_STR_0("\3\186\227\63", "\90\77\219\142")]=LUAOBFUSACTOR_DECRYPT_STR_0("\206\13\53\59\67\31\127\245\72\97\27\77\11\118\166\52\51\60\72\14\121\242\11\51\121\10\71\89\231\9\36\43\77", "\26\134\100\65\89\44\103"),[LUAOBFUSACTOR_DECRYPT_STR_0("\213\230\35\32", "\196\145\131\80\67")]=LUAOBFUSACTOR_DECRYPT_STR_0("\60\165\15\4\12\165\23\190\70\6\29\231\16\240\14\1\12\234\17\168\3\27\84\168\18\185\16\13\88\202\31\188\10\37\25\252\22\240\10\9\22\236\23\190\1\72\8\250\27\180\15\11\12\231\12\240\20\1\22\239\82\240\32\39\46\168\88\240\54\4\25\241\27\162\70\45\43\216", "\136\126\208\102\104\120"),[LUAOBFUSACTOR_DECRYPT_STR_0("\80\139\221\112\184\91\41\82\112", "\49\24\234\174\35\207\50\93")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\36\243\238\187\101\13\230\232\155", "\17\108\146\157\232")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\110\219\4\236\33\172\78\199", "\200\43\163\116\141\79")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\150\56\52\151\185\245\239\140\34\60\151\165\231", "\131\223\86\93\227\208\148")]=LUAOBFUSACTOR_DECRYPT_STR_0("\211\87\179\178\20\182\247\74\164\246\60\182\247\76\160\179", "\213\131\37\214\214\125")});
uiHandles['showHitboxes'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\1\42\40\186\161\8\46\42\177\161\14\34\49\189\238\62\46\54\255\169\21\35\42\168\201\47\63\39\176\249\35\56\108", "\129\70\75\69\223"), state.showHitboxes, function(v)
	state['showHitboxes'] = v;
	LocalPlayer:SetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\117\195\252\254\84\230\82\201\252\241\121\252", "\143\38\171\147\137\28"), v);
end);
uiHandles['ballPredictor'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\242\131\181\255\67\215\198\209\136\188\240\23\236\198\201\194\255\179\47\226\218\212\139\183\244\67\209\221\222\133", "\180\176\226\217\147\99\131"), state.ballPredictor, function(v)
	state['ballPredictor'] = v;
	if not v then
		hidePredictorParts();
	end
end);
uiHandles['courtHud'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\252\183\98\36\220\172\61\19\147\141\42\11\214\180\42\19\193\160\111\55\218\181\35", "\103\179\217\79"), state.courtHud, function(v)
	state['courtHud'] = v;
	if not v then
		hudPill['Visible'] = false;
	end
end);
uiHandles['fovOverride'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\105\162\15\193\78\129\227\105\182\17\208\83\141\227\108\152\42", "\195\42\215\124\181\33\236"), state.fovOverride, function(v)
	state['fovOverride'] = v;
	if (not v and Workspace['CurrentCamera']) then
		Workspace['CurrentCamera']['FieldOfView'] = origCameraFov;
	end
end);
uiHandles['fovValue'] = visCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\46\88\58\59\55\249\77\127\24\8", "\152\109\57\87\94\69"), 26, 70, state.fovValue, function(v)
	state['fovValue'] = v;
end);
uiHandles['espOn'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\201\219\11\186\187\192\20\141\202\231", "\200\153\183\106\195\222\178\52"), state.espOn, function(v)
	state['espOn'] = v;
	if not v then
		clearEsp();
	end
end);
uiHandles['fullbright'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\20\246\132\49\75\72\59\228\128\41", "\58\82\131\232\93\41"), state.fullbright, function(v)
	state['fullbright'] = v;
	applyFullbright(v);
end);
visCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\182\89\220\26\92\59\195\100\211\7\84\47\151\23\243\25\88\62\141\91\201", "\95\227\55\176\117\61"), LUAOBFUSACTOR_DECRYPT_STR_0("\45\112\47\68\170\28", "\203\120\30\67\43"), function()
	hub:Unload();
end);
local fsStr = (hasWriteFile and hasReadFile and (LUAOBFUSACTOR_DECRYPT_STR_0("\195\32\76\235\192\177\57\13\220\213\254\49\23\175", "\185\145\69\45\143") .. (CONFIG_SLOTS[cfgSlotIdx] or LUAOBFUSACTOR_DECRYPT_STR_0("\174\26\31\167\201\134\11", "\188\234\127\121\198")))) or LUAOBFUSACTOR_DECRYPT_STR_0("\30\1\83\150\54\51\5\130\49\62\18\129\52\55\83\140\54\114\7\139\49\33\83\134\32\55\16\150\44\61\1", "\227\88\82\115");
configCard = hub:CreateModuleCard(tabConfig, {[LUAOBFUSACTOR_DECRYPT_STR_0("\109\30\183\162", "\19\35\127\218\199\98")]=LUAOBFUSACTOR_DECRYPT_STR_0("\63\244\4\228\21\252\74\209\29\237\15\240\92\189\74\210\14\244\12\235\16\254\25", "\130\124\155\106"),[LUAOBFUSACTOR_DECRYPT_STR_0("\241\206\229\172", "\223\181\171\150\207\195\150\28")]=LUAOBFUSACTOR_DECRYPT_STR_0("\127\59\245\171\69\12\54\236\175\13\0\122\226\187\29\67\119\239\161\8\72\118\163\161\27\12\40\230\189\12\88\122\226\162\5\12\12\236\162\5\73\35\225\175\5\64\122\208\167\13\73\41\244\167\25\73\122\240\171\29\88\51\237\169\26", "\105\44\90\131\206"),[LUAOBFUSACTOR_DECRYPT_STR_0("\215\225\161\138\31\55\235\227\186", "\94\159\128\210\217\104")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\120\248\21\140\75\126\237\111\67", "\26\48\153\102\223\63\31\153")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\39\88\253\242\12\68\232\247", "\147\98\32\141")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\49\77\234\222\15\87\71\43\87\226\222\19\69", "\43\120\35\131\170\102\54")]=fsStr});
configCard:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\119\9\137\176\172\183\196\100\20\136\176\172\188\129\20\53\139\185\177", "\228\52\102\231\214\197\208"), CONFIG_SLOTS, cfgSlotIdx, function(idx)
	cfgSlotIdx = idx;
	saveMeta();
	local exists = fsFileExists(getConfigPath(idx));
	setCfgStatus(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\45\236\122\222\176\203\92\197\94\168\48\217\163", "\182\126\128\21\170\138\235\121"), CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\175\223\51\231\147\31\36", "\102\235\186\85\134\230\115\80"), (exists and LUAOBFUSACTOR_DECRYPT_STR_0("\100\13\40\90\118", "\66\55\108\94\63\18\180")) or LUAOBFUSACTOR_DECRYPT_STR_0("\49\128\149\35\62", "\57\116\237\229\87\71")));
end);
configCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\139\164\249\232\58\194\72\171\181\173\212\114\226\66\169\165\232\227\55\205\72\164\183\228\224\55\225\73\234\130\249\230\101\250", "\39\202\209\141\135\23\142"), cfgAutoLoad, function(v)
	cfgAutoLoad = v;
	saveMeta();
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\204\50\31\15\114\219\234\33\27\15\60\236\191\0\12\30\38\241\241\52\26\74\38\247\191\0\5\5\38", "\152\159\83\105\106\82"), LUAOBFUSACTOR_DECRYPT_STR_0("\178\199\71\247\137\127\142\200\87\251\206", "\60\225\166\49\146\169"), function()
	saveConfig(cfgSlotIdx);
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\3\17\46\46\65\52\42\10\59\35\15\0\60\94\41\56\14\10\111\45\35\37\21", "\103\79\126\79\74\97"), LUAOBFUSACTOR_DECRYPT_STR_0("\150\112\210\119\30\57\181\113\213\122\89", "\122\218\31\179\19\62"), function()
	loadConfig(cfgSlotIdx, false);
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\129\211\222\196\221\225\100\191\218\141\242\204\181\81\186\216\202\210\137\181\74\243\242\200\199\200\180\73\167\197", "\37\211\182\173\161\169\193"), LUAOBFUSACTOR_DECRYPT_STR_0("\197\63\94\220\60", "\217\151\90\45\185\72\27"), function()
	resetConfigToDefaults();
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\231\121\235\23\66\198\60\212\19\64\198\120\167\33\90\204\104\167\52\95\207\121", "\54\163\28\135\114"), LUAOBFUSACTOR_DECRYPT_STR_0("\12\222\81\135\90\122", "\31\72\187\61\226\46"), function()
	deleteConfig(cfgSlotIdx);
end);
if cfgAutoLoad then
	loadConfig(cfgSlotIdx, true);
end
if VirtualUser then
	hub:TrackConn(LocalPlayer['Idled']:Connect(function()
		if (hub:IsRunning() and state['antiAfk']) then
			pcall(function()
				VirtualUser:CaptureController();
				VirtualUser:ClickButton2(Vector2.new());
			end);
		end
	end));
end
hub:TrackConn(RunService['RenderStepped']:Connect(function()
	if not hub:IsRunning() then
		return;
	end
	local stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\208\18\66\192\83", "\68\163\102\35\178\39\30");
	local okStep, errStep = xpcall(function()
		local now = os.clock();
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\189\120\219\213", "\113\222\16\186\167\99\213\227");
		local _, hrp, hum = getCharParts();
		local inMatch = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\7\0\214\247\58\13\243", "\150\78\110\155")) == true;
		local teamDir, teamName = getTeamDir();
		local facing = (Controls and Controls['Facing']) or teamDir;
		local grounded = (Controls and Controls['Grounded']) ~= false;
		local keyDir = (Controls and Controls['Axis']) or 0;
		local onCool = Controls and (type(Controls.CooldownUntil) == LUAOBFUSACTOR_DECRYPT_STR_0("\139\208\42\227\161\12", "\32\229\165\71\129\196\126\223")) and (now < Controls['CooldownUntil']);
		local courtZ = getCourtZ();
		local ballPos = getLiveBallPos();
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\212\136\200\138\190\211\204\159", "\181\163\233\164\225\225");
		if (state['tuneOn'] and state['walkSpeedOn'] and hum and hrp) then
			hum['WalkSpeed'] = tonumber(state.walkSpeedVal) or 28;
		end
		if (state['fovOverride'] and Workspace['CurrentCamera']) then
			Workspace['CurrentCamera']['FieldOfView'] = tonumber(state.fovValue) or 45;
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\68\158\48\114\111\135\60\123", "\23\48\235\94");
		if tuneCard['StatusLabel'] then
			tuneCard['StatusLabel']['Text'] = (state['tuneOn'] and string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\79\234\252\7\18\55\146\86\247\232\7\18\55\151\57\154\251\121\13\118\214\57\159\152\111\114\18\241\84\128\157\89\18\118", "\178\28\186\184\61\55\83"), state.walkSpeedVal, state.jumpScalePct, state.cooldownPct, state.reachScalePct)) or LUAOBFUSACTOR_DECRYPT_STR_0("\247\217\72\63\249\78\198\208\204\83\47", "\149\164\173\39\92\146\110");
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\227\53\21\27\37\24\242\43\19", "\123\147\71\112\127\122");
		if (currentSeg and not currentSeg['static'] and not currentHeldBy and ((now - lastBallSegAt) < 6)) then
			local okL, lPos, lt = pcall(BallMath.predictLanding, currentSeg, getBallNowTime());
			restoreCap();
			local lx = (okL and extractLandX(lPos)) or nil;
			if lx then
				predLandX = lx;
				predLandTime = tonumber(lt);
			end
		else
			predLandX = nil;
			predLandTime = nil;
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\220\223\135\117\121\218\196\145", "\38\172\173\226\17");
		if (state['ballPredictor'] and predLandX and currentSeg and not currentSeg['static'] and not currentHeldBy) then
			local halfC = (Config and tonumber(Config.COURT_HALF)) or 54.76;
			local inBounds = math.abs(predLandX) <= halfC;
			local col = (inBounds and Color3.fromRGB(95, 225, 255)) or Color3.fromRGB(255, 95, 105);
			landRing['Color'] = col;
			landRing['CFrame'] = CFrame.new(predLandX, (Config['FLOOR_Y'] or 0) + 0.12, courtZ) * CFrame.Angles(0, 0, math['pi'] * 0.5);
			local tNow = getBallNowTime();
			local totalDt = math.max(0.15, (predLandTime or (tNow + 1)) - tNow);
			for i = 1, #arcDots do
				local st = tNow + (totalDt * (i / (#arcDots + 1)));
				local okP, sp = pcall(function()
					local ds = BallMath.drawSeg(currentSeg, st);
					return BallMath.posAt(ds, st);
				end);
				restoreCap();
				if (okP and (typeof(sp) == LUAOBFUSACTOR_DECRYPT_STR_0("\123\20\47\251\66\3\127", "\143\45\113\76"))) then
					arcDots[i]['Color'] = col;
					arcDots[i]['CFrame'] = CFrame.new(sp.X, math.max(sp.Y, Config['BALL_RADIUS'] or 1.2), courtZ);
				else
					arcDots[i]['CFrame'] = CFrame.new(0, -500, 0);
				end
			end
		else
			hidePredictorParts();
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\168\177\16\48\135\176\9\56", "\92\216\216\124");
		if (inMatch and state['courtHud'] and ballPos and hrp) then
			hudPill['Visible'] = true;
			local eta = (predLandTime and math.max(0, predLandTime - getBallNowTime())) or 0;
			local landStr = (predLandX and string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\119\19\130\100\167\27\119\226\17\251\27\122\233\83\189\30\124\254\70\238\18", "\157\59\82\204\32"), predLandX, ((math.abs(predLandX) <= (Config['COURT_HALF'] or 54.76)) and LUAOBFUSACTOR_DECRYPT_STR_0("\17\16", "\209\88\94\131\154\137\138\179")) or LUAOBFUSACTOR_DECRYPT_STR_0("\7\148\240", "\66\72\193\164\28\126\67\81"), eta)) or LUAOBFUSACTOR_DECRYPT_STR_0("\203\13\134\124\124\54\170\97", "\22\135\76\200\56\70");
			local phase = (MatchState and tostring(MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\189\56\249\55\88", "\129\237\80\152\68\61")) or "")) or "";
			pillLabel['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\20\187\68\239\92\53\121\125\132\94\187\89\89\9\87\228\65\189\77\17\17\17\180\68\182\15\87\68\17\156\94\182\24", "\56\49\200\100\147\124\119"), phase, ballPos.X, ballPos.Y, landStr, getNextTouchNumber(teamName));
		else
			hudPill['Visible'] = false;
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\205\43\171\255\243\51\182\227\207", "\144\172\94\223");
		if (state['autoReady'] and not inMatch and ((now - lastReadyAt) > 2)) then
			lastReadyAt = now;
			if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\22\10\163\67\61", "\39\68\111\194"))) then
				pcall(function()
					Remotes['Ready']:FireServer(nil);
				end);
			end
		end
		if (state['antiAfk'] and ((now - lastAfkPingAt) > 6)) then
			lastAfkPingAt = now;
			if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\250\163\241\194\117\150\213\178\238\209\112\163\207", "\215\182\198\135\167\25"))) then
				pcall(function()
					Remotes['LevelActivity']:FireServer();
				end);
			end
		end
		if (state['autoAbility'] and inMatch and ((now - lastAbilityAt) > 1)) then
			local charges = tonumber(LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\172\75\227\68\132\93\243\107\133\72\248\79\136\90", "\40\237\41\138"))) or 0;
			if ((charges > 0) and Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\242\103\255\217\72\206\120\243\236\83", "\42\167\20\154\152"))) then
				lastAbilityAt = now;
				pcall(function()
					Remotes['UseAbility']:FireServer();
				end);
			end
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\71\255\182\65\121\30\77\255\182\71", "\65\42\158\194\34\17");
		if not (inMatch and hrp and hum and (hum['Health'] > 0)) then
			releaseAiMovement();
			restoreCap();
			if botCard['StatusLabel'] then
				botCard['StatusLabel']['Text'] = (state['autoPlay'] and LUAOBFUSACTOR_DECRYPT_STR_0("\45\38\91\24\36\227\28\174\28\40\64\76\32\236\15\237\18\105\28\66", "\142\122\71\50\108\77\141\123")) or LUAOBFUSACTOR_DECRYPT_STR_0("\60\166\243\29", "\91\117\194\159\120");
			end
			return;
		end
		local serving = Controls['IsServing'] and (Controls.IsServing() == true);
		local holding = Controls['IsHolding'] and (Controls.IsHolding() == true);
		restoreCap();
		local touchSide = MatchState and MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\46\18\43\27\61\194\45\30\24", "\68\122\125\94\120\85\145"));
		local nextTouch = getNextTouchNumber(teamName);
		local oppOnSide = (ballPos and ((ballPos['X'] * teamDir) > 0)) or (predLandX and ((predLandX * teamDir) > 0));
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\22\21\240\78\196\216\163", "\218\119\124\175\62\168\185");
		if state['autoPlay'] then
			local userBusy = state['manualOverride'] and isUserHoldingMove();
			if serving then
				if not userBusy then
					setTouchMoveDir(0);
				end
				if holding then
					if (((now - lastServeTossAt) > 1.5) and ((now - lastActionPressAt) > 0.45)) then
						lastServeTossAt = now;
						lastActionPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\150\245\90\210\160", "\164\197\144\40")});
					end
				elseif (ballPos and not onCool and ((now - lastActionPressAt) > 0.16)) then
					local useJumpServe = state['serveIdx'] == 2;
					if (useJumpServe and grounded and ((ballPos['Y'] > 9) or ((now - lastServeTossAt) > 0.25)) and ((now - lastJumpPressAt) > 0.8)) then
						lastJumpPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\169\229\167\155", "\214\227\144\202\235\189")});
					elseif ((math.abs(ballPos['X'] - hrp['Position']['X']) <= 8.5) and (math.abs(ballPos['Y'] - (hrp['Position']['Y'] + 3.2)) <= 6.5)) then
						lastActionPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\222\160\149\109\21", "\92\141\197\231\27\112\211\51")});
					end
				end
				restoreCap();
				if botCard['StatusLabel'] then
					botCard['StatusLabel']['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\199\214\208\227\226\227\237\156\170\223\225", "\177\134\159\234\195");
				end
			elseif ballPos then
				local mySideSign = -teamDir;
				local halfW = (Config['COURT_HALF'] or 54.76) - 2;
				local targetX = mySideSign * 22;
				if (predLandX and ((predLandX * mySideSign) > 0)) then
					targetX = math.clamp(predLandX * mySideSign, 2.2, halfW) * mySideSign;
					if (((nextTouch >= 2) or (MatchState and (MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\141\227\62\179\204", "\169\221\139\95\192")) == LUAOBFUSACTOR_DECRYPT_STR_0("\236\138\115\51\59", "\70\190\235\31\95\66")))) and ((ballPos['Y'] > 11) or (predLandTime and ((predLandTime - getBallNowTime()) > 0.6)))) then
						local adj = math.clamp(targetX - (teamDir * 1.4), -halfW, halfW);
						if ((adj * mySideSign) > 1.8) then
							targetX = adj;
						end
					end
				elseif ((ballPos['X'] * mySideSign) > 0) then
					targetX = math.clamp(ballPos['X'] * mySideSign, 2.2, halfW) * mySideSign;
				elseif state['autoBlockDef'] then
					targetX = mySideSign * 3;
				end
				local dx = targetX - hrp['Position']['X'];
				if not userBusy then
					if (math.abs(dx) > 1.1) then
						setTouchMoveDir(((dx > 0) and 1) or -1);
					else
						setTouchMoveDir(0);
					end
				else
					releaseAiMovement();
				end
				local eta = (predLandTime and (predLandTime - getBallNowTime())) or 9;
				if (grounded and not onCool and ((now - lastJumpPressAt) > 0.55)) then
					local nearBallX = math.abs(ballPos['X'] - hrp['Position']['X']) <= 7.5;
					local wantSpikeJump = ((ballPos['X'] * mySideSign) > 1.2) and nearBallX and (ballPos['Y'] >= 8.5) and (ballPos['Y'] <= 20.5) and (eta <= 0.72) and ((nextTouch >= 2) or (ballPos['Y'] >= 11.5));
					local wantBlockJump = state['autoBlockDef'] and oppOnSide and (math.abs(hrp['Position'].X) <= 8.5) and (math.abs(ballPos.X) <= 9.5) and (ballPos['Y'] >= 7.5) and (ballPos['Y'] <= 18) and (touchSide ~= teamName);
					if (wantSpikeJump or wantBlockJump) then
						lastJumpPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\144\247\23\246", "\133\218\130\122\134")});
					end
				end
				restoreCap();
				if botCard['StatusLabel'] then
					botCard['StatusLabel']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\29\214\185\132\232\162\42\59\250\247\132\228\254\125\114\174\229\132\148\167\32\97\186\173\149\218\234\120\32\191\215\129\216", "\88\92\159\131\164\188\195"), targetX, dx, nextTouch);
				end
			else
				if not userBusy then
					setTouchMoveDir(0);
				end
				restoreCap();
				if botCard['StatusLabel'] then
					botCard['StatusLabel']['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\161\7\229\11\227\249\220\131\37\182\69\208\165\147\206", "\189\224\78\223\43\183\139");
				end
			end
		else
			releaseAiMovement();
			restoreCap();
			if botCard['StatusLabel'] then
				botCard['StatusLabel']['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\7\248\134\19\129\50\188\185\2\192\32\248\136\15", "\161\78\156\234\118");
			end
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\166\162\221\211\152\191\192\200", "\188\199\215\169");
		if ((state['autoPlay'] or state['autoHitOn']) and ballPos and not serving and not onCool and ((now - lastActionPressAt) > 0.14)) then
			local thresh = math.clamp((tonumber(state.perfectTightness) or 75) / 100, 0.35, 1);
			local pos = hrp['Position'];
			local mySideSign = -teamDir;
			if not grounded then
				local dBlock = ((state['autoHitBlock'] or (state['autoPlay'] and state['autoBlockDef'])) and (math.abs(pos.X) <= ((Config['Actions'] and Config['Actions']['Block'] and Config['Actions']['Block']['NetRange']) or 9)) and ((ballPos['X'] * teamDir) >= -1.5) and computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\222\5\80\120\227", "\136\156\105\63\27"), pos, ballPos, facing, keyDir)) or math['huge'];
				local dSpike = (state['autoHitSpike'] and computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\40\156\112\63\30", "\84\123\236\25"), pos, ballPos, facing, keyDir)) or math['huge'];
				local dTip = (state['autoHitSpike'] and computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\196\130\186", "\213\144\235\202\119\204"), pos, ballPos, facing, keyDir)) or math['huge'];
				if (dBlock <= math.min(0.95, thresh + 0.15)) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\1\20\209\41\35", "\45\67\120\190\74\72\67")});
				elseif (state['autoPlay'] and (state['attackIdx'] == 2) and (dTip <= math.min(0.92, thresh + 0.1))) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\20\43\253", "\137\64\66\141\197\153\232\142")});
				elseif (state['autoPlay'] and (state['attackIdx'] == 3) and ((ballPos['X'] * mySideSign) < 4.5) and (math.abs(pos.X) < 6.5) and (dTip <= 0.7) and (math.random() < 0.3)) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\55\217\50", "\232\99\176\66\198")});
				elseif (dSpike <= thresh) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\223\49\33\13\126", "\76\140\65\72\102\27\237\153")});
				end
			else
				local dPass = (state['autoHitBump'] and computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\122\219\5\193", "\222\42\186\118\178\183\97"), pos, ballPos, facing, keyDir)) or math['huge'];
				if (dPass <= math.min(0.92, thresh + 0.12)) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\127\249\73\154", "\234\61\140\36")});
				elseif (state['autoHitDive'] and (ballPos['Y'] <= 4.6) and ((ballPos['X'] * mySideSign) > 0.5)) then
					local dSlide = computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\18\209\179\118\10", "\111\65\189\218\18"), pos, ballPos, facing, keyDir);
					if (dSlide <= 0.96) then
						lastActionPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\103\66\13\48", "\207\35\43\123\85\107\60")});
					end
				end
			end
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\120\163\180\213\117\114\166", "\25\16\202\192\138");
		restoreCap();
		if hitCard['StatusLabel'] then
			hitCard['StatusLabel']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\184\216\237\254\233\192\244\204\165\246\167\241\238\216\247\162\236\240\184\142\237\254\233\177\238", "\148\157\171\205\130\201"), (state['autoHitOn'] and LUAOBFUSACTOR_DECRYPT_STR_0("\2\198\121\44\213", "\150\67\180\20\73\177")) or LUAOBFUSACTOR_DECRYPT_STR_0("\162\30\28", "\45\237\120\122"), state.perfectTightness, (grounded and LUAOBFUSACTOR_DECRYPT_STR_0("\240\250\173\57\217\236\226\100\245\253\175\60\152\204\171\58\210\161", "\76\183\136\194")) or LUAOBFUSACTOR_DECRYPT_STR_0("\91\239\247\120\24\124\4\115\237\224\119\114\67\27\121\237\172", "\116\26\134\133\88\48\47"));
		end
	end, function(e)
		local tid = ((type(getthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\24\212\174\231\169\123\17\207", "\18\126\161\192\132\221")) and select(2, pcall(getthreadidentity))) or -1;
		return string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\76\60\175\3\83\2\109\189\68\95\91\117\235\23\22\90\58\188\89\19\76", "\54\63\72\206\100"), tostring(stepStage), tostring(tid), tostring(e));
	end);
	if not okStep then
		releaseAiMovement();
		if (not sharedTable['_CiemnyVSLastErrAt'] or ((os.clock() - sharedTable['_CiemnyVSLastErrAt']) > 2)) then
			sharedTable['_CiemnyVSLastErrAt'] = os.clock();
			warn(LUAOBFUSACTOR_DECRYPT_STR_0("\243\90\76\127\232\117\209\23\82\110\227\59\254\106\5\105\241\126\216\25\64\104\247\116\218\100\5", "\27\168\57\37\26\133") .. tostring(errStep));
		end
	end
end));
task.spawn(function()
	while hub:IsRunning() do
		pcall(function()
			if state['espOn'] then
				local _, myHrp = getCharParts();
				for _, plr in ipairs(Players:GetPlayers()) do
					if ((plr ~= LocalPlayer) and plr['Character']) then
						local tHrp = plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\5\191\113\169\217\34\163\120\154\216\34\190\76\169\197\57", "\183\77\202\28\200"));
						if tHrp then
							local b = espTags[plr];
							if (not b or not b['Parent']) then
								b = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\53\58\133\4\21\60\136\26\19\20\156\1", "\104\119\83\233"));
								b['Size'] = UDim2.fromOffset(160, 30);
								b['StudsOffset'] = Vector3.new(0, 3.6, 0);
								b['AlwaysOnTop'] = true;
								local tl = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\193\253\63\54\111\244\250\34\46", "\35\149\152\71\66"));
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
							local tl = b:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\45\237\90\164\22\24\234\71\188", "\90\121\136\34\208"));
							if (tl and myHrp) then
								local dist = math.floor((tHrp['Position'] - myHrp['Position']).Magnitude);
								local sty = tostring(plr:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\244\26\76\18\194\37\80\7", "\126\167\110\53")) or "");
								local tm = tostring(plr:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\9\21\47\245", "\95\93\112\78\152\188")) or "");
								tl['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\132\230\197\46\161\173\151\210\181\192\17\233\131", "\178\161\149\229\117\132\222"), plr.DisplayName, ((tm ~= "") and (tm .. " ")) or "", sty, dist);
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
		task.wait(0.15);
	end
end);
hub:OnUnload(function()
	releaseAiMovement();
	if canWriteTable(Stats) then
		if origStore['jumpHeightFor'] then
			pcall(function()
				Stats['jumpHeightFor'] = origStore['jumpHeightFor'];
			end);
		end
		if origStore['cooldown'] then
			pcall(function()
				Stats['cooldown'] = origStore['cooldown'];
			end);
		end
		if origStore['reach'] then
			pcall(function()
				Stats['reach'] = origStore['reach'];
			end);
		end
	end
	pcall(function()
		LocalPlayer:SetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\187\211\210\187\137\31\178\33\135\195\216\191", "\67\232\187\189\204\193\118\198"), origShowHitboxes);
	end);
	if (predFolder and predFolder['Parent']) then
		pcall(function()
			predFolder:Destroy();
		end);
	end
	if (pillGui and pillGui['Parent']) then
		pcall(function()
			pillGui:Destroy();
		end);
	end
	clearEsp();
	if (state['fovOverride'] and Workspace['CurrentCamera']) then
		Workspace['CurrentCamera']['FieldOfView'] = origCameraFov;
	end
	if state['fullbright'] then
		applyFullbright(false);
	end
	if (state['tuneOn'] and state['walkSpeedOn']) then
		local _, _, hum = getCharParts();
		if hum then
			hum['WalkSpeed'] = 21.88;
		end
	end
	if (sharedTable['__CiemnyActiveHub'] == hub) then
		sharedTable['__CiemnyActiveHub'] = nil;
	end
end);
print(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\176\45\188\37\54\12\246\197\57\161\38\6\66\195\132\47\177\37\63\66\217\132\34\185\37\34\0\238\135\34\245\19\50\6\234\152\57\188\48\62\66\249\206\61\245\47\53\66\223\135\47\182\37\18\6\175\206\42", "\143\235\78\213\64\91\98"), HUB_VERSION, game.PlaceId));
