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
local HUB_VERSION = LUAOBFUSACTOR_DECRYPT_STR_0("\114\131\122\139\172", "\156\67\173\74\165");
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
local function safeRequire(inst)
	if (not inst or not inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\42\225\161\219\11\235\150\205\21\231\181\218", "\174\103\142\197"))) then
		return nil;
	end
	local ok, res = pcall(require, inst);
	restoreCap();
	if (ok and (res ~= nil)) then
		return res;
	end
	if ((type(getthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\80\61\81\59\49\87\247\88", "\152\54\72\63\88\69\62")) and (type(setthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\210\209\224\95\192\205\225\82", "\60\180\164\142"))) then
		local okId, prev = pcall(getthreadidentity);
		if (okId and (type(prev) == LUAOBFUSACTOR_DECRYPT_STR_0("\86\75\8\43\34\255", "\114\56\62\101\73\71\141")) and (prev ~= 2)) then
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
		pcall(Controls.TouchPress, bindList);
		restoreCap();
	end
end
local function safeTouchSet(actionName)
	if (Controls and (type(Controls.TouchPress) == LUAOBFUSACTOR_DECRYPT_STR_0("\55\20\220\183\236\217\178\63", "\221\81\97\178\212\152\176")) and (type(Controls.TouchRelease) == LUAOBFUSACTOR_DECRYPT_STR_0("\203\242\19\248\14\196\232\19", "\122\173\135\125\155"))) then
		pcall(Controls.TouchPress, {actionName});
		restoreCap();
		task.delay(0.05, function()
			pcall(Controls.TouchRelease, {actionName});
		end);
	end
end
local function isUserHoldingMove()
	local binds = Controls and Controls['Binds'];
	local lKey = (binds and binds['Left'] and Enum['KeyCode'][binds['Left']]) or Enum['KeyCode']['A'];
	local rKey = (binds and binds['Right'] and Enum['KeyCode'][binds['Right']]) or Enum['KeyCode']['D'];
	return UserInputService:IsKeyDown(lKey) or UserInputService:IsKeyDown(rKey);
end
local function updateBallPrediction()
	if (not currentSeg or currentSeg['static'] or currentHeldBy) then
		predLandX = nil;
		predLandTime = nil;
		return;
	end
	local ok, lx, lt = pcall(BallMath.predictLanding, currentSeg, getBallNowTime());
	restoreCap();
	if (ok and (type(lx) == LUAOBFUSACTOR_DECRYPT_STR_0("\138\212\13\187\58\35", "\168\228\161\96\217\95\81"))) then
		predLandX = lx;
		predLandTime = tonumber(lt);
	else
		predLandX = nil;
		predLandTime = nil;
	end
end
local function computeActionDistNorm(actionName, rootPos, ballPos, facing, keyDir)
	local nextTouch = getNextTouchNumber(LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\239\212\47\81", "\55\187\177\78\60\79")));
	local lastAct = (MatchState and MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\1\207\76\255\103\204\148\36\193\81", "\224\77\174\63\139\38\175"))) or nil;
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
	if (okR and (type(d) == LUAOBFUSACTOR_DECRYPT_STR_0("\138\84\85\44\129\83", "\78\228\33\56"))) then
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
local predFolder = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\232\113\190\7\128\220", "\229\174\30\210\99"));
predFolder['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\56\228\131\92\227\36\15\40\221\148\84\233\52\58\15\226\148", "\89\123\141\230\49\141\93");
predFolder['Parent'] = Workspace;
local landRing = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\195\112\228\24", "\42\147\17\150\108\112"));
landRing['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\63\180\40\123\203\233\1\162\36\113\224\218\6\168\42", "\136\111\198\77\31\135");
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
	local d = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\50\8\181\66", "\201\98\105\199\54\221\132\119"));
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
local oldPillGui = (LocalPlayer:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\137\0\130\56\7\39\139\172\5", "\204\217\108\227\65\98\85")) and LocalPlayer:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\110\207\244\252\41\210\121\214\252", "\160\62\163\149\133\76")):FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\245\169\8\34\205\207\150\62\27\198\218\165\0\42\215\196\185\42\58\202", "\163\182\192\109\79"))) or nil;
if oldPillGui then
	pcall(function()
		oldPillGui:Destroy();
	end);
end
local pillGui = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\7\37\18\197\240\58\1\21\201", "\149\84\70\96\160"));
pillGui['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\27\15\8\224\54\31\59\222\12\3\1\232\53\3\25\255\33\33\24\228", "\141\88\102\109");
pillGui['ResetOnSpawn'] = false;
pillGui['IgnoreGuiInset'] = true;
pillGui['DisplayOrder'] = 100;
pillGui['Parent'] = LocalPlayer:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\131\95\203\105\31\47\114\212\186", "\161\211\51\170\16\122\93\53")) or LocalPlayer:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\203\162\179\49\254\188\149\61\242", "\72\155\206\210"), 5);
local hudPill = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\96\104\85\3\54", "\83\38\26\52\110"));
hudPill['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\123\30\34\75\86\14\17\117\108\18\43\67\85\18\51\84\65", "\38\56\119\71");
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
Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\198\198\123\217\55\88\246\253", "\54\147\143\56\182\69"), hudPill)['CornerRadius'] = UDim.new(0, 8);
local pillStroke = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\227\168\204\93\205\217\138\250", "\191\182\225\159\41"));
pillStroke['Color'] = Color3.fromRGB(58, 72, 104);
pillStroke['Thickness'] = 1;
pillStroke['Parent'] = hudPill;
local pillLabel = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\31\23\48\65\167\134\192\46\30", "\162\75\114\72\53\235\231"));
pillLabel['Size'] = UDim2.new(1, -16, 1, 0);
pillLabel['Position'] = UDim2.fromOffset(8, 0);
pillLabel['BackgroundTransparency'] = 1;
pillLabel['Active'] = false;
pillLabel['Font'] = Enum['Font']['Code'];
pillLabel['TextSize'] = 12;
pillLabel['TextColor3'] = Color3.fromRGB(228, 234, 248);
pillLabel['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\175\19\113\208\103\66\165\24\104\199", "\98\236\92\36\130\51");
pillLabel['ZIndex'] = 21;
pillLabel['Parent'] = hudPill;
if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\134\24\0\182\118\188\180\36\161", "\80\196\121\108\218\37\200\213"))) then
	hub:TrackConn(Remotes['BallState']['OnClientEvent']:Connect(function(seg, heldBy)
		currentSeg = seg;
		currentHeldBy = heldBy;
		lastBallSegAt = os.clock();
		updateBallPrediction();
	end));
end
local CONFIG_SLOTS = {LUAOBFUSACTOR_DECRYPT_STR_0("\36\118\4\126\94\2\158", "\234\96\19\98\31\43\110"),LUAOBFUSACTOR_DECRYPT_STR_0("\42\26\85\206\184\50\196\70\45\83\201\167\119\143", "\235\102\127\50\167\204\18"),LUAOBFUSACTOR_DECRYPT_STR_0("\98\160\242\38\4\97\16\135\244\49\73", "\78\48\193\149\67\36"),LUAOBFUSACTOR_DECRYPT_STR_0("\4\12\129\17\79\57\16\135", "\33\80\126\224\120"),LUAOBFUSACTOR_DECRYPT_STR_0("\223\164\12\208\28\185", "\60\140\200\99\164")};
local CONFIG_KEYS = {LUAOBFUSACTOR_DECRYPT_STR_0("\131\241\2\39\183\139\224", "\194\231\148\100\70"),LUAOBFUSACTOR_DECRYPT_STR_0("\74\73\198\170\226", "\168\38\44\161\195\150"),LUAOBFUSACTOR_DECRYPT_STR_0("\146\253\133\115", "\118\224\156\226\22\80\136\214"),LUAOBFUSACTOR_DECRYPT_STR_0("\86\252\88\137\76\231\87\135", "\224\34\142\57"),LUAOBFUSACTOR_DECRYPT_STR_0("\205\171\202\201\38", "\110\190\199\165\189\19\145\61")};
local CONFIG_FOLDER = LUAOBFUSACTOR_DECRYPT_STR_0("\217\226\114\229\133\222\229\232\120\230\141\206\221\248", "\167\186\139\23\136\235");
local hasWriteFile = type(writefile) == LUAOBFUSACTOR_DECRYPT_STR_0("\28\160\134\14\14\188\135\3", "\109\122\213\232");
local hasReadFile = type(readfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\232\226\172\51\250\254\173\62", "\80\142\151\194");
local hasIsFile = type(isfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\5\211\121\79\23\207\120\66", "\44\99\166\23");
local hasDelFile = type(delfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\122\226\39\53\39\173\115\249", "\196\28\151\73\86\83");
local hasMakeDir = type(makefolder) == LUAOBFUSACTOR_DECRYPT_STR_0("\245\22\39\19\150\81\23\120", "\22\147\99\73\112\226\56\120");
local hasIsDir = type(isfolder) == LUAOBFUSACTOR_DECRYPT_STR_0("\190\96\236\246\153\177\122\236", "\237\216\21\130\149");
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
	local key = CONFIG_KEYS[slotIdx] or LUAOBFUSACTOR_DECRYPT_STR_0("\134\75\89\94\165\197\74", "\62\226\46\63\63\208\169");
	if useSubFolder then
		return CONFIG_FOLDER .. LUAOBFUSACTOR_DECRYPT_STR_0("\170\15\70\138\27\8\60\73\236\9\80\188", "\62\133\121\53\227\127\109\79") .. key .. LUAOBFUSACTOR_DECRYPT_STR_0("\94\30\33\250\216", "\194\112\116\82\149\182\206");
	end
	return LUAOBFUSACTOR_DECRYPT_STR_0("\58\161\73\21\206\251\49\47\187\115", "\110\89\200\44\120\160\130") .. key .. LUAOBFUSACTOR_DECRYPT_STR_0("\229\201\88\73\77", "\45\203\163\43\38\35\42\91");
end
local function getMetaPath()
	if useSubFolder then
		return CONFIG_FOLDER .. LUAOBFUSACTOR_DECRYPT_STR_0("\157\147\207\42\131\172\71\197\140\204\38\184\164\81\198\132\146\41\148\166\90", "\52\178\229\188\67\231\201");
	end
	return LUAOBFUSACTOR_DECRYPT_STR_0("\34\72\85\9\249\69\28\55\82\111\9\242\72\34\111\75\67\11\249", "\67\65\33\48\100\151\60");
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
		return ok and (type(body) == LUAOBFUSACTOR_DECRYPT_STR_0("\204\243\188\209\253\216", "\147\191\135\206\184")) and (#body > 0);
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
		return HttpService:JSONEncode({[LUAOBFUSACTOR_DECRYPT_STR_0("\151\36\169\213\241\87\170", "\210\228\72\198\161\184\51")]=cfgSlotIdx,[LUAOBFUSACTOR_DECRYPT_STR_0("\55\92\231\31\95\193\55\77", "\174\86\41\147\112\19")]=cfgAutoLoad});
	end);
	if (okEnc and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\72\20\159\2\43\8", "\203\59\96\237\107\69\111\113"))) then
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
	if not (okR and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\55\2\190\232\63\247", "\183\68\118\204\129\81\144")) and (#raw > 0)) then
		return;
	end
	local okD, data = pcall(function()
		return HttpService:JSONDecode(raw);
	end);
	if (okD and (type(data) == LUAOBFUSACTOR_DECRYPT_STR_0("\26\172\114\232\14", "\226\110\205\16\132\107"))) then
		if (type(data.slotIdx) == LUAOBFUSACTOR_DECRYPT_STR_0("\229\214\237\219\68\249", "\33\139\163\128\185")) then
			cfgSlotIdx = math.clamp(math.floor(data.slotIdx), 1, #CONFIG_SLOTS);
		end
		if (type(data.autoLoad) == LUAOBFUSACTOR_DECRYPT_STR_0("\85\87\11\210\82\89\10", "\190\55\56\100")) then
			cfgAutoLoad = data['autoLoad'];
		end
	end
end
local function syncAllUiFromState()
	for key, card in pairs(cardHandles) do
		if (card and (type(card.SetState) == LUAOBFUSACTOR_DECRYPT_STR_0("\80\186\50\29\7\234\252\88", "\147\54\207\92\126\115\131")) and (type(state[key]) == LUAOBFUSACTOR_DECRYPT_STR_0("\15\62\58\113\8\127\3", "\30\109\81\85\29\109"))) then
			pcall(function()
				card:SetState(state[key]);
			end);
		end
	end
	for key, ctrl in pairs(uiHandles) do
		if (ctrl and (type(ctrl.Set) == LUAOBFUSACTOR_DECRYPT_STR_0("\249\100\90\181\34\215\243\241", "\156\159\17\52\214\86\190")) and (state[key] ~= nil)) then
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
	LocalPlayer:SetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\157\231\178\171\134\230\169\190\161\247\184\175", "\220\206\143\221"), state['showHitboxes'] == true);
	applyFullbright(state.fullbright);
end
local function saveConfig(slotIdx)
	if not hasWriteFile then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\160\78\109\2\214\205\196\135\116\33\22\218\192\215\198\53\35\24\152\219\192\143\105\40\17\209\192\215\207", "\178\230\29\77\119\184\172"));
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
	if not (okEnc and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\230\170\24\18\121\255", "\152\149\222\106\123\23"))) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\238\39\224\70\245\219\39\255\79\176\217\124\182\105\134\242\8\182\70\167\207\41\228", "\213\189\70\150\35"));
		return false;
	end
	local okW, wErr = pcall(writefile, getConfigPath(idx), raw);
	if not okW then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\124\84\98\13\15\83\117\1\67\80\112\82\15", "\104\47\53\20") .. tostring(wErr));
		return false;
	end
	saveMeta();
	setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\144\77\151\25\184\85\227", "\111\195\44\225\124\220") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\252\67\6\114\190\167\204", "\203\184\38\96\19\203")));
	return true;
end
local function loadConfig(slotIdx, silentIfMissing)
	if not hasReadFile then
		if not silentIfMissing then
			setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\31\64\57\84\192\56\101\120\72\194\56\113\117\68\142\113\125\118\1\220\60\114\125\71\199\53\118\48", "\174\89\19\25\33"));
		end
		return false;
	end
	local idx = slotIdx or cfgSlotIdx;
	local path = getConfigPath(idx);
	if not fsFileExists(path) then
		if not silentIfMissing then
			setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\10\31\66\90\238\199\24\35\29\70\20\183", "\107\79\114\50\46\151\231") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\29\163\179\40\159\53\163", "\160\89\198\213\73\234\89\215")));
		end
		return false;
	end
	local okR, raw = pcall(readfile, path);
	if not (okR and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\91\101\166\247\203\79", "\165\40\17\212\158")) and (#raw > 0)) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\201\214\9\55\102\227\216\1\63\35\225\131\72\38\40\247\220\9\55\39\231\213\13\115\32\236\213\13", "\70\133\185\104\83"));
		return false;
	end
	local okD, parsed = pcall(function()
		return HttpService:JSONDecode(raw);
	end);
	if not (okD and (type(parsed) == LUAOBFUSACTOR_DECRYPT_STR_0("\16\68\70\38\204", "\169\100\37\36\74"))) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\44\136\163\84\64\129\163\89\12\130\166\10\64\142\172\70\1\139\171\84\64\173\145\127\46", "\48\96\231\194"));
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
	setCfgStatus(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\228\85\15\41\28\220\245\195\141\73\78\101\92\220\239\136\205\67\29\100", "\227\168\58\110\77\121\184\207"), CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\95\57\185\65\164\215\101", "\197\27\92\223\32\209\187\17"), applied));
	return true;
end
local function resetConfigToDefaults()
	for k, v in pairs(DEFAULT_STATE) do
		state[k] = v;
	end
	syncAllUiFromState();
	setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\49\90\208\254\23\31\215\244\67\91\198\253\2\74\207\239\16", "\155\99\63\163"));
end
local function deleteConfig(slotIdx)
	local idx = slotIdx or cfgSlotIdx;
	local path = getConfigPath(idx);
	if not fsFileExists(path) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\172\222\181\133\176\138\133\145\181\130\249\128\135\221\164\153\188\222\194", "\228\226\177\193\237\217") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\16\181\37\231\33\188\55", "\134\84\208\67")));
		return;
	end
	if hasDelFile then
		local ok = pcall(delfile, path);
		setCfgStatus((ok and (LUAOBFUSACTOR_DECRYPT_STR_0("\55\169\138\89\7\169\130\6\83", "\60\115\204\230") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\195\63\237\113\242\54\255", "\16\135\90\139")))) or LUAOBFUSACTOR_DECRYPT_STR_0("\112\113\10\54\90\81\56\82\117\15\63\75\80", "\24\52\20\102\83\46\52"));
	elseif hasWriteFile then
		pcall(writefile, path, LUAOBFUSACTOR_DECRYPT_STR_0("\223\50", "\111\164\79\65\68"));
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\229\213\134\223\60\239\194\131\195", "\138\166\185\227\190\78") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\239\113\195\54\71\47\13", "\121\171\20\165\87\50\67")));
	end
end
loadMeta();
local tabAuto = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\231\45\173\57\249\50\202\57\160", "\98\166\88\217\86\217"), "A");
local tabTune = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\219\249\111\4\139\217\248\226\57\71\198\233\226\255\117", "\188\150\150\25\97\230"), "M");
local tabVisual = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\236\128\76\23\13\225\201\201\25\66\41\222\234", "\141\186\233\63\98\108"), "V");
local tabConfig = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\210\229\34\176\44\246", "\69\145\138\76\214"), "C");
local botCard = hub:CreateModuleCard(tabAuto, {[LUAOBFUSACTOR_DECRYPT_STR_0("\94\206\132\140", "\118\16\175\233\233\223")]=LUAOBFUSACTOR_DECRYPT_STR_0("\170\173\117\154\251\159\114\203\180\57\186\247\203\95\132\144", "\29\235\228\85\219\142\235"),[LUAOBFUSACTOR_DECRYPT_STR_0("\25\209\169\222", "\50\93\180\218\189\23\46\71")]=LUAOBFUSACTOR_DECRYPT_STR_0("\255\177\79\67\4\200\90\223\167\80\95\4\222\73\210\168\23\12\87\217\90\200\161\72\0\4\204\73\205\183\94\95\8\156\66\203\169\75\95\4\154\8\205\180\82\71\65\207\7\220\168\84\79\79\207\8\221\168\94\77\74\208\81\158\178\82\77\4\210\73\202\173\77\73\4\255\71\208\176\73\67\72\207", "\40\190\196\59\44\36\188"),[LUAOBFUSACTOR_DECRYPT_STR_0("\20\68\207\135\238\124\25\41\86", "\109\92\37\188\212\154\29")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\33\247\180\194\63\94\1\235", "\58\100\143\196\163\81")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\51\76\42\183\54\72\233\33\20", "\110\122\34\67\195\95\41\133")]=state['autoPlay'],[LUAOBFUSACTOR_DECRYPT_STR_0("\92\191\82\94\223\116\189\104\94\215\97\164\72", "\182\21\209\59\42")]=LUAOBFUSACTOR_DECRYPT_STR_0("\158\83\201\24\97\162\247\100\209\28\47\186\181\78", "\222\215\55\165\125\65"),[LUAOBFUSACTOR_DECRYPT_STR_0("\3\223\229\18\243\207\234\79\40", "\42\76\177\166\122\146\161\141")]=function(v)
	state['autoPlay'] = v;
	if not v then
		releaseAiMovement();
	end
end});
cardHandles['autoPlay'] = botCard;
uiHandles['manualOverride'] = botCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\149\139\16\221\124\54\132\163\69\249\113\127\169\143\69\230\118\122\161\131\11\201\57\87\234\174", "\22\197\234\101\174\25"), state.manualOverride, function(v)
	state['manualOverride'] = v;
end);
uiHandles['attackIdx'] = botCard:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\12\61\183\156\87\187\195\135\46\63\229\239\98\182\219\131", "\230\77\84\197\188\22\207\183"), ATTACK_MODES, state.attackIdx, function(idx)
	state['attackIdx'] = idx;
end);
uiHandles['serveIdx'] = botCard:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\216\1\210\243\204\146\245\39\239\17\134\200\149\177\245", "\85\153\116\166\156\236\193\144"), SERVE_MODES, state.serveIdx, function(idx)
	state['serveIdx'] = idx;
end);
uiHandles['autoBlockDef'] = botCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\133\245\89\188\164\46\161\244\13\145\232\15\167\235\13\151\225\6\161\238\94\182", "\96\196\128\45\211\132"), state.autoBlockDef, function(v)
	state['autoBlockDef'] = v;
end);
uiHandles['autoReady'] = botCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\20\152\111\80\146\157\177\217\49\148\59\125\215\187\163\221\48\131\59\114\211\187\183\208\48\158", "\184\85\237\27\63\178\207\212"), state.autoReady, function(v)
	state['autoReady'] = v;
end);
local hitCard = hub:CreateModuleCard(tabAuto, {[LUAOBFUSACTOR_DECRYPT_STR_0("\38\88\4\90", "\63\104\57\105")]=LUAOBFUSACTOR_DECRYPT_STR_0("\59\130\182\66\14\132\176\4\42\146\176\75\70\175\173\80\31\130\182\4\67\170\165\74\30\134\168\4\42\148\183\77\24\147\237", "\36\107\231\196"),[LUAOBFUSACTOR_DECRYPT_STR_0("\121\176\177\132", "\231\61\213\194")]=LUAOBFUSACTOR_DECRYPT_STR_0("\40\184\41\124\73\185\47\122\14\170\56\97\26\237\14\99\0\166\56\63\73\157\60\96\26\225\125\87\0\187\56\63\73\172\51\119\73\143\49\124\10\166\125\114\29\237\50\99\29\164\48\114\5\237\53\122\29\175\50\107\73\185\52\126\0\163\58\51\30\165\52\127\12\237\36\124\28\237\48\124\31\168", "\19\105\205\93"),[LUAOBFUSACTOR_DECRYPT_STR_0("\129\9\205\178\43\168\28\203\146", "\95\201\104\190\225")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\138\211\209\207\161\207\196\202", "\174\207\171\161")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\196\240\4\231\241\214\225\209\3", "\183\141\158\109\147\152")]=state['autoHitOn'],[LUAOBFUSACTOR_DECRYPT_STR_0("\5\7\239\24\37\8\234\63\56\8\242\25\63", "\108\76\105\134")]=LUAOBFUSACTOR_DECRYPT_STR_0("\202\215\188\228\202", "\174\139\165\209\129"),[LUAOBFUSACTOR_DECRYPT_STR_0("\140\189\193\201\199\13\119\125\167", "\24\195\211\130\161\166\99\16")]=function(v)
	state['autoHitOn'] = v;
end});
cardHandles['autoHitOn'] = hitCard;
uiHandles['autoHitSpike'] = hitCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\103\22\253\35\19\38\67\17\239\41\80\2\6\48\249\37\88\19\6\76\169\24\90\6", "\118\38\99\137\76\51"), state.autoHitSpike, function(v)
	state['autoHitSpike'] = v;
end);
uiHandles['autoHitBump'] = hitCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\220\51\17\29\73\2\232\43\21\82\70\96\207\35\6\23\0\54\248\102\77\34\8\51\238\111", "\64\157\70\101\114\105"), state.autoHitBump, function(v)
	state['autoHitBump'] = v;
end);
uiHandles['autoHitBlock'] = hitCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\97\189\179\236\80\110\173\179\163\50\76\167\164\232", "\112\32\200\199\131"), state.autoHitBlock, function(v)
	state['autoHitBlock'] = v;
end);
uiHandles['autoHitDive'] = hitCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\13\69\72\183\131\143\43\58\85\28\139\194\189\39\108\24\112\183\212\235\0\45\92\80\241", "\66\76\48\60\216\163\203"), state.autoHitDive, function(v)
	state['autoHitDive'] = v;
end);
uiHandles['perfectTightness'] = hitCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\146\143\109\241\80\214\100\142\143\116\250\81\201\100\142\142\107\246\76\198\43\182\130\57\187\26\135", "\68\218\230\25\147\63\174"), 35, 100, state.perfectTightness, function(v)
	state['perfectTightness'] = v;
end);
local tuneCard = hub:CreateModuleCard(tabTune, {[LUAOBFUSACTOR_DECRYPT_STR_0("\131\43\94\73", "\214\205\74\51\44")]=LUAOBFUSACTOR_DECRYPT_STR_0("\215\67\244\249\122\255\66\246\188\49\186\127\246\253\99\186\97\237\248\126\252\69\231\238\100", "\23\154\44\130\156"),[LUAOBFUSACTOR_DECRYPT_STR_0("\53\163\190\173", "\115\113\198\205\206\86")]=LUAOBFUSACTOR_DECRYPT_STR_0("\167\91\247\95\138\67\190\109\133\91\245\105\148\82\251\94\200\23\212\79\137\71\214\95\141\80\246\78\200\23\223\89\144\94\241\84\196\101\251\89\139\65\251\72\157\23\184\26\172\94\234\88\139\79\190\108\141\68\235\91\136\23\204\95\133\84\246\26\144\66\240\83\138\80", "\58\228\55\158"),[LUAOBFUSACTOR_DECRYPT_STR_0("\156\136\195\29\40\172\33\161\154", "\85\212\233\176\78\92\205")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\111\64\152\227\68\92\141\230", "\130\42\56\232")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\195\187\45\247\73\62\230\154\42", "\95\138\213\68\131\32")]=state['tuneOn'],[LUAOBFUSACTOR_DECRYPT_STR_0("\3\38\168\87\127\43\36\146\87\119\62\61\178", "\22\74\72\193\35")]=LUAOBFUSACTOR_DECRYPT_STR_0("\31\109\235\91\39\57\215\76\45\109\247", "\56\76\25\132"),[LUAOBFUSACTOR_DECRYPT_STR_0("\113\207\136\46\206\80\198\174\34", "\175\62\161\203\70")]=function(v)
	state['tuneOn'] = v;
	if not v then
		local _, _, hum = getCharParts();
		if hum then
			local st = (Stats['walkSpeed'] and pcall(Stats.walkSpeed, {[LUAOBFUSACTOR_DECRYPT_STR_0("\15\205\198\22\49", "\85\92\189\163\115")]=1}) and 21) or 21.88;
			hum['WalkSpeed'] = st;
		end
	end
end});
cardHandles['tuneOn'] = tuneCard;
uiHandles['walkSpeedOn'] = tuneCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\6\186\53\42\59\165\52\61\105\155\49\52\34\159\32\61\44\168", "\88\73\204\80"), state.walkSpeedOn, function(v)
	state['walkSpeedOn'] = v;
end);
uiHandles['walkSpeedVal'] = tuneCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\25\130\28\77\26\202\43\134\20\6\97\201\58\150\20\85\102\201\103", "\186\78\227\112\38\73"), 18, 65, state.walkSpeedVal, function(v)
	state['walkSpeedVal'] = v;
end);
uiHandles['jumpScalePct'] = tuneCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\214\66\240\69\19\82\249\94\250\93\71\58\207\84\252\89\86\58\180\18\180", "\26\156\55\157\53\51"), 100, 220, state.jumpScalePct, function(v)
	state['jumpScalePct'] = v;
end);
uiHandles['cooldownPct'] = tuneCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\173\219\2\208\183\94\204\251\25\214\180\84\131\207\24\153\240\21\197", "\48\236\184\118\185\216"), 45, 100, state.cooldownPct, function(v)
	state['cooldownPct'] = v;
end);
uiHandles['reachScalePct'] = tuneCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\205\180\67\50\192\44\165\139\94\35\218\53\233\253\100\51\206\56\224\253\31\117\134", "\84\133\221\55\80\175"), 100, 160, state.reachScalePct, function(v)
	state['reachScalePct'] = v;
end);
local utilCard = hub:CreateModuleCard(tabTune, {[LUAOBFUSACTOR_DECRYPT_STR_0("\147\230\41\163", "\60\221\135\68\198\167")]=LUAOBFUSACTOR_DECRYPT_STR_0("\207\191\241\143\75\205\231\184\235\207\2\237\252\188\241\141\75\215\233\253\190\195\118\204\250\178\234\138\67\213", "\185\142\221\152\227\34"),[LUAOBFUSACTOR_DECRYPT_STR_0("\124\192\68\249", "\151\56\165\55\154\35\83")]=LUAOBFUSACTOR_DECRYPT_STR_0("\129\86\17\225\224\87\23\231\167\68\0\252\179\3\0\255\181\74\21\254\165\71\69\239\162\74\9\231\180\90\69\231\174\3\23\239\172\79\12\235\179\15\69\207\174\87\12\163\129\101\46\162\224\119\23\239\169\77\12\224\167\3\67\174\148\86\17\225\178\74\4\226\224\80\13\225\178\87\6\251\180\80", "\142\192\35\101"),[LUAOBFUSACTOR_DECRYPT_STR_0("\254\116\58\144\240\133\184\21\222", "\118\182\21\73\195\135\236\204")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\32\61\9\115\16\12\233\29\47", "\157\104\92\122\32\100\109")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\134\190\223\203\51\35\136\175", "\203\195\198\175\170\93\71\237")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\7\69\55\193\88\16\240\29\95\63\193\68\2", "\156\78\43\94\181\49\113")]=LUAOBFUSACTOR_DECRYPT_STR_0("\64\237\197\167\18", "\25\18\136\164\195\107\35")});
uiHandles['autoAbility'] = utilCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\201\56\189\64\50\136\211\177\239\42\172\93\50\157\195\177\228\36\189\86\50\181\207\248\218\44\165\67\107", "\216\136\77\201\47\18\220\161"), state.autoAbility, function(v)
	state['autoAbility'] = v;
end);
uiHandles['antiAfk'] = utilCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\12\226\63\211\69\253\164\6\172\99\246\13\202\135\33\205\40\206\1\202\139\57\245\107\145\72\234\139\63\248\62\219\4\233\145\40\254\98", "\226\77\140\75\186\104\188"), state.antiAfk, function(v)
	state['antiAfk'] = v;
end);
utilCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\138\222\209\40\65\249\250\194\62\70\183\199\222\56\15\155\207\220\51\15\151\193\199", "\47\217\174\176\95"), LUAOBFUSACTOR_DECRYPT_STR_0("\154\220\122\14", "\70\216\189\22\98\210\52\24"), function()
	if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\238\205\162\142\221\211\209\164", "\179\186\191\195\231"))) then
		pcall(function()
			Remotes['Training']:FireServer(LUAOBFUSACTOR_DECRYPT_STR_0("\219\62\20\232", "\132\153\95\120"));
		end);
		pcall(function()
			Remotes['Training']:FireServer(LUAOBFUSACTOR_DECRYPT_STR_0("\130\183\28\59\242", "\192\209\210\110\77\151\186"));
		end);
	end
end);
utilCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\197\13\54\236\237\132\175\67\7\241\246\208\160\55\48\232\246\202\233\13\37\169\210\203\228\6", "\164\128\99\66\137\159"), LUAOBFUSACTOR_DECRYPT_STR_0("\52\134\238\185\12\140\169\138\18\136\224\176", "\222\96\233\137"), function()
	if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\141\161\166\22\134\250\254\190", "\144\217\211\199\127\232\147"))) then
		local inTrain = MatchState and (MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\213\32\58\45", "\36\152\79\94\72\181\37\98")) == LUAOBFUSACTOR_DECRYPT_STR_0("\227\202\70\54\217\209\73\56", "\95\183\184\39"));
		pcall(function()
			Remotes['Training']:FireServer((inTrain and LUAOBFUSACTOR_DECRYPT_STR_0("\144\39\238\50", "\98\213\95\135\70\52\224")) or LUAOBFUSACTOR_DECRYPT_STR_0("\205\183\200\101\64", "\52\158\195\169\23"));
		end);
	end
end);
utilCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\73\183\59\100\198\22\110\153\104\185\60\96\198\1\110\159\117\174\59\117\138", "\235\26\220\82\20\230\85\27"), LUAOBFUSACTOR_DECRYPT_STR_0("\187\170\224\210\52\188\180\253", "\20\232\193\137\162"), function()
	if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\22\202\209\169\245\133\22\125", "\17\66\191\165\198\135\236\119"))) then
		pcall(function()
			Remotes['Tutorial']:FireServer(LUAOBFUSACTOR_DECRYPT_STR_0("\60\164\167\3", "\177\111\207\206\115\159\136\140"));
		end);
	end
end);
utilCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\35\128\2\17\148\125\90\4\141\9\84\231\70\88\11\136\28", "\63\101\233\112\116\180\47"), LUAOBFUSACTOR_DECRYPT_STR_0("\241\62\236\22\225", "\86\163\91\141\114\152"), function()
	if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\97\14\117\119\35", "\90\51\107\20\19"))) then
		pcall(function()
			Remotes['Ready']:FireServer(nil);
		end);
	end
end);
local visCard = hub:CreateModuleCard(tabVisual, {[LUAOBFUSACTOR_DECRYPT_STR_0("\163\241\136\234", "\93\237\144\229\143")]=LUAOBFUSACTOR_DECRYPT_STR_0("\61\255\228\27\4\94\16\229\188\89\41\71\25\250\176\41\25\67\17\255\243\13\4\84\85\176\176\58\10\75\16\228\241", "\38\117\150\144\121\107"),[LUAOBFUSACTOR_DECRYPT_STR_0("\9\190\253\57", "\90\77\219\142")]=LUAOBFUSACTOR_DECRYPT_STR_0("\196\17\40\53\88\74\115\232\68\47\60\67\9\58\238\13\53\59\67\31\127\245\72\97\53\69\17\127\166\38\32\53\64\42\123\242\12\97\53\77\9\126\239\10\38\121\92\21\127\226\13\34\45\67\21\58\244\13\47\62\0\71\92\201\50\97\127\12\55\118\231\29\36\43\12\34\73\214", "\26\134\100\65\89\44\103"),[LUAOBFUSACTOR_DECRYPT_STR_0("\217\226\35\16\179\248\247\51\43", "\196\145\131\80\67")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\54\177\21\59\12\233\10\165\21", "\136\126\208\102\104\120")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\93\146\222\66\161\86\56\85", "\49\24\234\174\35\207\50\93")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\37\252\244\156\120\13\254\206\156\112\24\231\238", "\17\108\146\157\232")]=LUAOBFUSACTOR_DECRYPT_STR_0("\123\209\17\233\38\171\95\204\6\173\14\171\95\202\2\232", "\200\43\163\116\141\79")});
uiHandles['showHitboxes'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\152\55\48\134\240\218\230\176\56\125\171\185\224\225\176\46\56\144\240\188\208\183\57\42\171\185\224\225\176\46\56\144\249", "\131\223\86\93\227\208\148"), state.showHitboxes, function(v)
	state['showHitboxes'] = v;
	LocalPlayer:SetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\208\77\185\161\53\188\247\71\185\174\24\166", "\213\131\37\214\214\125"), v);
end);
uiHandles['ballPredictor'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\4\42\41\179\161\18\57\36\181\228\37\63\42\173\248\102\109\101\147\224\40\47\44\177\230\102\25\44\177\230", "\129\70\75\69\223"), state.ballPredictor, function(v)
	state['ballPredictor'] = v;
	if not v then
		hidePredictorParts();
	end
end);
uiHandles['courtHud'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\105\197\190\202\115\250\84\223\179\221\121\227\67\198\246\253\110\246\6\251\250\229\112", "\143\38\171\147\137\28"), state.courtHud, function(v)
	state['courtHud'] = v;
	if not v then
		hudPill['Visible'] = false;
	end
end);
uiHandles['fovOverride'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\243\151\170\231\12\238\148\243\131\180\246\17\226\148\246\173\143", "\180\176\226\217\147\99\131"), state.fovOverride, function(v)
	state['fovOverride'] = v;
	if (not v and Workspace['CurrentCamera']) then
		Workspace['CurrentCamera']['FieldOfView'] = origCameraFov;
	end
end);
uiHandles['fovValue'] = visCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\240\184\34\2\193\184\111\33\252\143", "\103\179\217\79"), 26, 70, state.fovValue, function(v)
	state['fovValue'] = v;
end);
uiHandles['espOn'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\122\187\29\204\68\158\227\111\132\44", "\195\42\215\124\181\33\236"), state.espOn, function(v)
	state['espOn'] = v;
	if not v then
		clearEsp();
	end
end);
uiHandles['fullbright'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\43\76\59\50\39\234\4\94\63\42", "\152\109\57\87\94\69"), state.fullbright, function(v)
	state['fullbright'] = v;
	applyFullbright(v);
end);
visCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\204\217\6\172\191\214\20\155\250\197\3\179\170\146\119\164\252\214\4\175\167", "\200\153\183\106\195\222\178\52"), LUAOBFUSACTOR_DECRYPT_STR_0("\7\237\132\50\72\94", "\58\82\131\232\93\41"), function()
	hub:Unload();
end);
local fsStr = (hasWriteFile and hasReadFile and (LUAOBFUSACTOR_DECRYPT_STR_0("\177\82\209\17\68\127\159\23\227\25\82\43\217\23", "\95\227\55\176\117\61") .. (CONFIG_SLOTS[cfgSlotIdx] or LUAOBFUSACTOR_DECRYPT_STR_0("\60\123\37\74\190\20\106", "\203\120\30\67\43")))) or LUAOBFUSACTOR_DECRYPT_STR_0("\215\22\13\250\215\240\51\76\230\213\240\39\65\234\153\254\43\13\251\209\248\54\13\234\193\244\38\88\251\214\227", "\185\145\69\45\143");
configCard = hub:CreateModuleCard(tabConfig, {[LUAOBFUSACTOR_DECRYPT_STR_0("\164\30\20\163", "\188\234\127\121\198")]=LUAOBFUSACTOR_DECRYPT_STR_0("\27\61\29\133\49\53\83\176\57\36\22\145\120\116\83\179\42\61\21\138\52\55\0", "\227\88\82\115"),[LUAOBFUSACTOR_DECRYPT_STR_0("\103\26\169\164", "\19\35\127\218\199\98")]=LUAOBFUSACTOR_DECRYPT_STR_0("\47\250\28\231\80\187\6\237\29\255\70\162\29\238\30\237\81\247\5\227\24\183\74\237\14\187\24\231\15\254\30\162\29\247\6\162\42\244\6\238\25\226\8\227\16\247\74\209\21\255\15\241\11\242\26\231\92\232\15\246\8\242\4\229\15", "\130\124\155\106"),[LUAOBFUSACTOR_DECRYPT_STR_0("\253\202\229\156\180\255\104\188\221", "\223\181\171\150\207\195\150\28")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\100\59\240\157\29\77\46\246\189", "\105\44\90\131\206")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\218\248\162\184\6\58\250\228", "\94\159\128\210\217\104")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\121\247\15\171\86\126\245\73\68\248\18\170\76", "\26\48\153\102\223\63\31\153")]=fsStr});
configCard:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\33\79\227\245\11\71\173\195\16\79\235\250\14\69\173\192\14\79\249", "\147\98\32\141"), CONFIG_SLOTS, cfgSlotIdx, function(idx)
	cfgSlotIdx = idx;
	saveMeta();
	local exists = fsFileExists(getConfigPath(idx));
	setCfgStatus(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\43\79\236\222\92\22\14\11\3\171\143\21\31", "\43\120\35\131\170\102\54"), CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\112\3\129\183\176\188\144", "\228\52\102\231\214\197\208"), (exists and LUAOBFUSACTOR_DECRYPT_STR_0("\45\225\99\207\238", "\182\126\128\21\170\138\235\121")) or LUAOBFUSACTOR_DECRYPT_STR_0("\174\215\37\242\159", "\102\235\186\85\134\230\115\80")));
end);
configCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\118\25\42\80\63\248\45\86\8\126\108\119\216\39\84\24\59\91\50\247\45\89\10\55\88\50\219\44\23\63\42\94\96\192", "\66\55\108\94\63\18\180"), cfgAutoLoad, function(v)
	cfgAutoLoad = v;
	saveMeta();
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\39\140\147\50\103\122\1\159\151\50\41\77\84\190\128\35\51\80\26\138\150\119\51\86\84\190\137\56\51", "\57\116\237\229\87\71"), LUAOBFUSACTOR_DECRYPT_STR_0("\153\176\251\226\55\205\72\164\183\228\224", "\39\202\209\141\135\23\142"), function()
	saveConfig(cfgSlotIdx);
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\211\60\8\14\114\203\250\39\29\3\60\255\236\115\15\24\61\245\191\0\5\5\38", "\152\159\83\105\106\82"), LUAOBFUSACTOR_DECRYPT_STR_0("\173\201\80\246\137\127\142\200\87\251\206", "\60\225\166\49\146\169"), function()
	loadConfig(cfgSlotIdx, false);
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\29\27\60\47\21\71\14\18\35\106\50\2\59\10\38\36\6\20\111\10\32\106\37\2\41\31\58\38\21\20", "\103\79\126\79\74\97"), LUAOBFUSACTOR_DECRYPT_STR_0("\136\122\192\118\74", "\122\218\31\179\19\62"), function()
	resetConfigToDefaults();
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\151\211\193\196\221\164\5\128\215\219\196\205\225\118\191\217\217\129\239\168\73\182", "\37\211\182\173\161\169\193"), LUAOBFUSACTOR_DECRYPT_STR_0("\211\63\65\220\60\126", "\217\151\90\45\185\72\27"), function()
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
	local stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\208\104\230\0\66", "\54\163\28\135\114");
	local okStep, errStep = xpcall(function()
		local now = os.clock();
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\43\211\92\144", "\31\72\187\61\226\46");
		local _, hrp, hum = getCharParts();
		local inMatch = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\234\8\110\211\83\125\44", "\68\163\102\35\178\39\30")) == true;
		local teamDir, teamName = getTeamDir();
		local facing = (Controls and Controls['Facing']) or teamDir;
		local grounded = (Controls and Controls['Grounded']) ~= false;
		local keyDir = (Controls and Controls['Axis']) or 0;
		local onCool = Controls and (type(Controls.CooldownUntil) == LUAOBFUSACTOR_DECRYPT_STR_0("\176\101\215\197\6\167", "\113\222\16\186\167\99\213\227")) and (now < Controls['CooldownUntil']);
		local courtZ = getCourtZ();
		local ballPos = getLiveBallPos();
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\57\15\247\253\17\8\244\224", "\150\78\110\155");
		if (state['tuneOn'] and state['walkSpeedOn'] and hum and hrp) then
			hum['WalkSpeed'] = tonumber(state.walkSpeedVal) or 28;
		end
		if (state['fovOverride'] and Workspace['CurrentCamera']) then
			Workspace['CurrentCamera']['FieldOfView'] = tonumber(state.fovValue) or 45;
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\145\208\41\228\155\18\189\76", "\32\229\165\71\129\196\126\223");
		if tuneCard['StatusLabel'] then
			tuneCard['StatusLabel']['Text'] = (state['tuneOn'] and string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\240\185\224\219\196\209\131\163\233\177\219\144\199\204\129\193\162\241\153\204\192\196\196\149\241\172\229\162\169\143\134\141\129\196", "\181\163\233\164\225\225"), state.walkSpeedVal, state.jumpScalePct, state.cooldownPct, state.reachScalePct)) or LUAOBFUSACTOR_DECRYPT_STR_0("\99\159\49\116\91\203\13\99\81\159\45", "\23\48\235\94");
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\108\200\221\89\104\48\211\112\217", "\178\28\186\184\61\55\83");
		if (currentSeg and not currentSeg['static'] and not currentHeldBy and ((now - lastBallSegAt) < 6)) then
			local okL, lx, lt = pcall(BallMath.predictLanding, currentSeg, getBallNowTime());
			restoreCap();
			if (okL and (type(lx) == LUAOBFUSACTOR_DECRYPT_STR_0("\202\216\74\62\247\28", "\149\164\173\39\92\146\110"))) then
				predLandX = lx;
				predLandTime = tonumber(lt);
			end
		else
			predLandX = nil;
			predLandTime = nil;
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\227\53\21\27\37\13\250\52", "\123\147\71\112\127\122");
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
				if (okP and (typeof(sp) == LUAOBFUSACTOR_DECRYPT_STR_0("\250\200\129\101\73\222\158", "\38\172\173\226\17"))) then
					arcDots[i]['Color'] = col;
					arcDots[i]['CFrame'] = CFrame.new(sp.X, math.max(sp.Y, Config['BALL_RADIUS'] or 1.2), courtZ);
				else
					arcDots[i]['CFrame'] = CFrame.new(0, -500, 0);
				end
			end
		else
			hidePredictorParts();
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\93\24\32\227\114\25\57\235", "\143\45\113\76");
		if (inMatch and state['courtHud'] and ballPos and hrp) then
			hudPill['Visible'] = true;
			local eta = (predLandTime and math.max(0, predLandTime - getBallNowTime())) or 0;
			local landStr = (predLandX and string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\148\153\50\24\226\248\89\114\233\190\92\116\253\171\92\121\246\234\26\47\241", "\92\216\216\124"), predLandX, ((math.abs(predLandX) <= (Config['COURT_HALF'] or 54.76)) and LUAOBFUSACTOR_DECRYPT_STR_0("\114\28", "\157\59\82\204\32")) or LUAOBFUSACTOR_DECRYPT_STR_0("\23\11\215", "\209\88\94\131\154\137\138\179"), eta)) or LUAOBFUSACTOR_DECRYPT_STR_0("\4\128\234\88\68\99\124\111", "\66\72\193\164\28\126\67\81");
			local phase = (MatchState and tostring(MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\215\36\169\75\35", "\22\135\76\200\56\70")) or "")) or "";
			pillLabel['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\200\35\184\56\29\195\172\28\212\126\21\164\195\97\254\104\24\175\220\54\177\100\65\161\200\35\184\56\29\213\215\117\252", "\129\237\80\152\68\61"), phase, ballPos.X, ballPos.Y, landStr, getNextTouchNumber(teamName));
		else
			hudPill['Visible'] = false;
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\80\189\16\252\35\26\81\66\171", "\56\49\200\100\147\124\119");
		if (state['autoReady'] and not inMatch and ((now - lastReadyAt) > 2)) then
			lastReadyAt = now;
			if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\254\59\190\244\213", "\144\172\94\223"))) then
				pcall(function()
					Remotes['Ready']:FireServer(nil);
				end);
			end
		end
		if (state['antiAfk'] and ((now - lastAfkPingAt) > 6)) then
			lastAfkPingAt = now;
			if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\8\10\180\66\40\46\161\83\45\25\171\83\61", "\39\68\111\194"))) then
				pcall(function()
					Remotes['LevelActivity']:FireServer();
				end);
			end
		end
		if (state['autoAbility'] and inMatch and ((now - lastAbilityAt) > 1)) then
			local charges = tonumber(LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\247\164\238\203\112\163\207\133\239\198\107\176\211\181", "\215\182\198\135\167\25"))) or 0;
			if ((charges > 0) and Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\184\90\239\105\143\64\230\65\153\80", "\40\237\41\138"))) then
				lastAbilityAt = now;
				pcall(function()
					Remotes['UseAbility']:FireServer();
				end);
			end
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\202\117\238\251\66\248\115\251\236\79", "\42\167\20\154\152");
		if not (inMatch and hrp and hum and (hum['Health'] > 0)) then
			releaseAiMovement();
			restoreCap();
			if botCard['StatusLabel'] then
				botCard['StatusLabel']['Text'] = (state['autoPlay'] and LUAOBFUSACTOR_DECRYPT_STR_0("\125\255\171\86\120\47\77\190\164\77\99\97\71\255\182\65\121\111\4\176", "\65\42\158\194\34\17")) or LUAOBFUSACTOR_DECRYPT_STR_0("\51\35\94\9", "\142\122\71\50\108\77\141\123");
			end
			return;
		end
		local serving = Controls['IsServing'] and (Controls.IsServing() == true);
		local holding = Controls['IsHolding'] and (Controls.IsHolding() == true);
		restoreCap();
		local touchSide = MatchState and MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\33\173\234\27\51\38\171\251\29", "\91\117\194\159\120"));
		local nextTouch = getNextTouchNumber(teamName);
		local oppOnSide = (ballPos and ((ballPos['X'] * teamDir) > 0)) or (predLandX and ((predLandX * teamDir) > 0));
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\27\20\1\8\57\240\61", "\68\122\125\94\120\85\145");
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
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\36\25\221\72\205", "\218\119\124\175\62\168\185")});
					end
				elseif (ballPos and not onCool and ((now - lastActionPressAt) > 0.16)) then
					local useJumpServe = state['serveIdx'] == 2;
					if (useJumpServe and grounded and ((ballPos['Y'] > 9) or ((now - lastServeTossAt) > 0.25)) and ((now - lastJumpPressAt) > 0.8)) then
						lastJumpPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\143\229\69\212", "\164\197\144\40")});
					elseif ((math.abs(ballPos['X'] - hrp['Position']['X']) <= 8.5) and (math.abs(ballPos['Y'] - (hrp['Position']['Y'] + 3.2)) <= 6.5)) then
						lastActionPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\176\245\184\157\216", "\214\227\144\202\235\189")});
					end
				end
				restoreCap();
				if botCard['StatusLabel'] then
					botCard['StatusLabel']['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\204\140\221\59\35\182\65\42\228\171\128", "\92\141\197\231\27\112\211\51");
				end
			elseif ballPos then
				local mySideSign = -teamDir;
				local halfW = (Config['COURT_HALF'] or 54.76) - 2;
				local targetX = mySideSign * 22;
				if (predLandX and ((predLandX * mySideSign) > 0)) then
					targetX = math.clamp(predLandX * mySideSign, 2.2, halfW) * mySideSign;
					if (((nextTouch >= 2) or (MatchState and (MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\214\247\139\176\212", "\177\134\159\234\195")) == LUAOBFUSACTOR_DECRYPT_STR_0("\143\234\51\172\208", "\169\221\139\95\192")))) and ((ballPos['Y'] > 11) or (predLandTime and ((predLandTime - getBallNowTime()) > 0.6)))) then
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
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\244\158\114\47", "\70\190\235\31\95\66")});
					end
				end
				restoreCap();
				if botCard['StatusLabel'] then
					botCard['StatusLabel']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\155\203\64\166\209\187\240\29\227\241\250\218\71\163\171\235\228\90\174\225\162\191\95\168\180\188\171\90\250\165\142\167\30", "\133\218\130\122\134"), targetX, dx, nextTouch);
				end
			else
				if not userBusy then
					setTouchMoveDir(0);
				end
				restoreCap();
				if botCard['StatusLabel'] then
					botCard['StatusLabel']['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\29\214\185\132\232\177\57\63\244\234\202\219\237\118\114", "\88\92\159\131\164\188\195");
				end
			end
		else
			releaseAiMovement();
			restoreCap();
			if botCard['StatusLabel'] then
				botCard['StatusLabel']['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\169\42\179\78\151\247\157\179\58\190\69\211\233\196", "\189\224\78\223\43\183\139");
			end
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\47\233\158\25\254\38\245\158", "\161\78\156\234\118");
		if ((state['autoPlay'] or state['autoHitOn']) and ballPos and not serving and not onCool and ((now - lastActionPressAt) > 0.14)) then
			local thresh = math.clamp((tonumber(state.perfectTightness) or 75) / 100, 0.35, 1);
			local pos = hrp['Position'];
			local mySideSign = -teamDir;
			if not grounded then
				local dBlock = ((state['autoHitBlock'] or (state['autoPlay'] and state['autoBlockDef'])) and (math.abs(pos.X) <= ((Config['Actions'] and Config['Actions']['Block'] and Config['Actions']['Block']['NetRange']) or 9)) and ((ballPos['X'] * teamDir) >= -1.5) and computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\133\187\198\223\172", "\188\199\215\169"), pos, ballPos, facing, keyDir)) or math['huge'];
				local dSpike = (state['autoHitSpike'] and computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\207\25\86\112\237", "\136\156\105\63\27"), pos, ballPos, facing, keyDir)) or math['huge'];
				local dTip = (state['autoHitSpike'] and computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\47\133\105", "\84\123\236\25"), pos, ballPos, facing, keyDir)) or math['huge'];
				if (dBlock <= math.min(0.95, thresh + 0.15)) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\210\135\165\20\167", "\213\144\235\202\119\204")});
				elseif (state['autoPlay'] and (state['attackIdx'] == 2) and (dTip <= math.min(0.92, thresh + 0.1))) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\23\17\206", "\45\67\120\190\74\72\67")});
				elseif (state['autoPlay'] and (state['attackIdx'] == 3) and ((ballPos['X'] * mySideSign) < 4.5) and (math.abs(pos.X) < 6.5) and (dTip <= 0.7) and (math.random() < 0.3)) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\20\43\253", "\137\64\66\141\197\153\232\142")});
				elseif (dSpike <= thresh) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\48\192\43\173\141", "\232\99\176\66\198")});
				end
			else
				local dPass = (state['autoHitBump'] and computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\220\32\59\21", "\76\140\65\72\102\27\237\153"), pos, ballPos, facing, keyDir)) or math['huge'];
				if (dPass <= math.min(0.92, thresh + 0.12)) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\104\207\27\194", "\222\42\186\118\178\183\97")});
				elseif (state['autoHitDive'] and (ballPos['Y'] <= 4.6) and ((ballPos['X'] * mySideSign) > 0.5)) then
					local dSlide = computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\110\224\77\142\88", "\234\61\140\36"), pos, ballPos, facing, keyDir);
					if (dSlide <= 0.96) then
						lastActionPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\5\212\172\119", "\111\65\189\218\18")});
					end
				end
			end
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\75\66\15\10\7\94\163", "\207\35\43\123\85\107\60");
		restoreCap();
		if hitCard['StatusLabel'] then
			hitCard['StatusLabel']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\53\185\224\246\57\68\163\167\226\109\126\175\179\249\35\48\239\164\175\60\48\182\224\175\106", "\25\16\202\192\138"), (state['autoHitOn'] and LUAOBFUSACTOR_DECRYPT_STR_0("\220\217\160\231\173", "\148\157\171\205\130\201")) or LUAOBFUSACTOR_DECRYPT_STR_0("\12\210\114", "\150\67\180\20\73\177"), state.perfectTightness, (grounded and LUAOBFUSACTOR_DECRYPT_STR_0("\170\10\21\88\131\28\90\5\175\13\23\93\194\60\19\91\136\81", "\45\237\120\122")) or LUAOBFUSACTOR_DECRYPT_STR_0("\246\225\176\108\159\219\178\37\220\237\237\14\219\231\161\39\158", "\76\183\136\194"));
		end
	end, function(e)
		local tid = ((type(getthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\124\243\235\59\68\70\27\116", "\116\26\134\133\88\48\47")) and select(2, pcall(getthreadidentity))) or -1;
		return string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\13\213\161\227\184\47\91\210\224\237\185\47\91\210\224\225\175\96\67\132\179", "\18\126\161\192\132\221"), tostring(stepStage), tostring(tid), tostring(e));
	end);
	if not okStep then
		releaseAiMovement();
		if (not sharedTable['_CiemnyVSLastErrAt'] or ((os.clock() - sharedTable['_CiemnyVSLastErrAt']) > 2)) then
			sharedTable['_CiemnyVSLastErrAt'] = os.clock();
			warn(LUAOBFUSACTOR_DECRYPT_STR_0("\100\43\167\1\91\81\49\224\19\66\89\104\152\55\22\76\60\171\20\22\90\58\188\11\68\98\104", "\54\63\72\206\100") .. tostring(errStep));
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
						local tHrp = plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\224\76\72\123\235\116\193\93\119\117\234\111\248\88\87\110", "\27\168\57\37\26\133"));
						if tHrp then
							local b = espTags[plr];
							if (not b or not b['Parent']) then
								b = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\15\163\112\164\213\34\171\110\172\240\56\163", "\183\77\202\28\200"));
								b['Size'] = UDim2.fromOffset(160, 30);
								b['StudsOffset'] = Vector3.new(0, 3.6, 0);
								b['AlwaysOnTop'] = true;
								local tl = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\35\54\145\28\59\50\139\13\27", "\104\119\83\233"));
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
							local tl = b:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\193\253\63\54\111\244\250\34\46", "\35\149\152\71\66"));
							if (tl and myHrp) then
								local dist = math.floor((tHrp['Position'] - myHrp['Position']).Magnitude);
								local sty = tostring(plr:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\42\252\91\188\63\50\237\91", "\90\121\136\34\208")) or "");
								local tm = tostring(plr:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\243\11\84\19", "\126\167\110\53")) or "");
								tl['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\120\3\110\195\153\44\120\3\110\189\216\50\0", "\95\93\112\78\152\188"), plr.DisplayName, ((tm ~= "") and (tm .. " ")) or "", sty, dist);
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
		LocalPlayer:SetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\242\253\138\2\204\183\198\195\250\157\16\247", "\178\161\149\229\117\132\222"), origShowHitboxes);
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
print(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\179\216\212\169\172\24\191\109\159\207\219\145\225\58\169\34\140\222\217\236\151\25\170\47\141\194\223\173\173\26\230\16\129\223\216\191\182\31\182\38\200\205\152\191\225\25\168\99\184\215\220\175\164\63\162\99\205\223", "\67\232\187\189\204\193\118\198"), HUB_VERSION, game.PlaceId));
