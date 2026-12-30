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
local TeleportService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\156\120\112\45\3\123\232\87\155\120\110\62\26\119\255", "\35\200\29\28\72\115\20\154"));
local Lighting = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\53\182\214\215\153\37\58\30", "\84\121\223\177\191\237\76"));
local Workspace = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\140\89\219\171\41\64\49\194\190", "\161\219\54\169\192\90\48\80"));
local okVu, VirtualUser = pcall(function()
	return game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\127\75\18\49\92\67\12\16\90\71\18", "\69\41\34\96"));
end);
if not okVu then
	VirtualUser = nil;
end
local LocalPlayer = Players['LocalPlayer'];
if not LocalPlayer then
	return;
end
local function restoreCap()
	if (type(setthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\186\214\217\9\22\34\179\205", "\75\220\163\183\106\98")) then
		pcall(setthreadidentity, 8);
	end
end
local function withGameCap(fn, a1, a2, a3, a4, a5)
	if (type(fn) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\4\175\133\52\205\11\181\133", "\185\98\218\235\87")) then
		return false, nil;
	end
	if (type(setthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\205\41\41\229\202\163\196\50", "\202\171\92\71\134\190")) then
		pcall(setthreadidentity, 2);
	end
	local ok, r1, r2, r3 = pcall(fn, a1, a2, a3, a4, a5);
	restoreCap();
	return ok, r1, r2, r3;
end
local function safeRequire(inst)
	if (not inst or not inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\4\206\40\157\37\196\31\139\59\200\60\156", "\232\73\161\76"))) then
		return nil;
	end
	local ok, res = pcall(require, inst);
	restoreCap();
	if (ok and (res ~= nil)) then
		return res;
	end
	if (type(setthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\189\204\76\94\10\178\214\76", "\126\219\185\34\61")) then
		pcall(setthreadidentity, 2);
		local ok2, res2 = pcall(require, inst);
		restoreCap();
		if (ok2 and (res2 ~= nil)) then
			return res2;
		end
	end
	return nil;
end
restoreCap();
local genv = ((type(getgenv) == LUAOBFUSACTOR_DECRYPT_STR_0("\10\219\80\113\106\126\252\233", "\135\108\174\62\18\30\23\147")) and getgenv()) or nil;
local sharedTable = genv or _G;
if (genv and (type(genv._CiemnyJBSUnload) == LUAOBFUSACTOR_DECRYPT_STR_0("\176\252\36\200\12\167\60\201", "\167\214\137\74\171\120\206\83"))) then
	pcall(genv._CiemnyJBSUnload);
	genv['_CiemnyJBSUnload'] = nil;
end
if (sharedTable['__CiemnyActiveHub'] and (type(sharedTable['__CiemnyActiveHub'].Unload) == LUAOBFUSACTOR_DECRYPT_STR_0("\141\229\60\94\236\174\132\254", "\199\235\144\82\61\152"))) then
	pcall(function()
		sharedTable['__CiemnyActiveHub']:Unload();
	end);
end
local HubUI = (genv and genv['_CiemnyHubUI']) or _G['_CiemnyHubUI'] or nil;
if not HubUI then
	local okGet, src = pcall(function()
		return game:HttpGet(REPO_BASE .. LUAOBFUSACTOR_DECRYPT_STR_0("\4\25\171\46\72\3\176\101\11\3\184", "\75\103\118\217"));
	end);
	if (not okGet or (type(src) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\212\64\98\29\183\25", "\126\167\52\16\116\217")) or (#src == 0)) then
		warn(LUAOBFUSACTOR_DECRYPT_STR_0("\243\45\41\133\185\23\229\134\57\52\134\137\89\214\201\52\58\192\150\24\242\204\110\19\137\185\12\240\201\58\47\146\238\89\250\201\39\44\133\176\89\232\199\110\38\133\160\26\244\136\45\47\146\177\86\233\193\96\44\149\181", "\156\168\78\64\224\212\121"));
		return;
	end
	local fn, err = loadstring(src);
	if not fn then
		warn(LUAOBFUSACTOR_DECRYPT_STR_0("\60\237\172\203\10\224\188\128\16\250\163\243\71\196\164\212\29\174\135\207\9\234\229\253\14\227\176\194\6\250\170\220\93\174\141\219\5\219\140\142\4\225\168\222\14\226\160\142\1\239\172\194\2\234\255\142", "\174\103\142\197") .. tostring(err));
		return;
	end
	local okRun, res = pcall(fn);
	if (not okRun or (type(res) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\66\41\93\52\32", "\152\54\72\63\88\69\62"))) then
		warn(LUAOBFUSACTOR_DECRYPT_STR_0("\239\199\231\89\217\202\247\18\195\208\232\97\148\238\239\70\206\132\204\93\218\192\174\111\221\201\251\80\213\208\225\78\142\132\198\73\214\241\199\28\221\202\231\72\148\194\239\85\216\193\234\6\148", "\60\180\164\142") .. tostring(res));
		return;
	end
	HubUI = res;
end
local JBSFolder = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\114\124\54", "\114\56\62\101\73\71\141")) or ReplicatedStorage:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\146\203\232", "\164\216\137\187"), 12);
local SharedFolder = JBSFolder and (JBSFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\225\238\48\160\163\250", "\107\178\134\81\210\198\158")) or JBSFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\11\6\131\212\175\60", "\202\88\110\226\166"), 10));
local PlayerScripts = LocalPlayer:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\243\3\131\238\207\209\60\129\229\195\211\27\145", "\170\163\111\226\151")) or LocalPlayer:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\33\60\179\33\75\37\26\18\34\187\40\90\36", "\73\113\80\210\88\46\87"), 10);
local ClientFolder = PlayerScripts and (PlayerScripts:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\171\14\254\49\235\136\41\195\6", "\135\225\76\173\114")) or PlayerScripts:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\48\207\139\147\160\180\162\20\249", "\199\122\141\216\208\204\221"), 12));
if (not SharedFolder or not ClientFolder) then
	warn(LUAOBFUSACTOR_DECRYPT_STR_0("\150\222\25\245\117\248\180\147\7\228\126\203\237\247\17\234\98\182\143\220\30\244\56\197\164\208\5\252\121\226\162\207\74\176\82\212\158\157\29\255\124\227\161\216\3\176\118\249\185\157\22\255\109\248\169", "\150\205\189\112\144\24"));
	return;
end
local CoreFolder = ClientFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\6\139\173\73", "\112\69\228\223\44\100\232\113"));
local GameplayFolder = ClientFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\243\30\10\214\166\112\135\205", "\230\180\127\103\179\214\28"));
local ConfigMod = safeRequire(SharedFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\175\10\81\64\237\70", "\128\236\101\63\38\132\33")));
local ChairsMod = safeRequire(SharedFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\143\161\16\77\164\248", "\175\204\201\113\36\214\139")));
local SongsMod = safeRequire(SharedFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\116\195\59\219\23", "\100\39\172\85\188")));
local ArrangerMod = safeRequire(SharedFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\140\106\171\129\61\170\125\171", "\83\205\24\217\224")));
local ProgressionMod = safeRequire(SharedFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\214\215\194\58\244\192\222\46\239\202\195", "\93\134\165\173")));
local ThrowablesMod = safeRequire(SharedFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\138\250\211\205\45\207\176\114\187\225", "\30\222\146\161\162\90\174\210")));
local ActionsMod = CoreFolder and safeRequire(CoreFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\196\77\100\3\234\64\99", "\106\133\46\16")));
local ClockMod = CoreFolder and safeRequire(CoreFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\123\44\124\255\81", "\32\56\64\19\156\58")));
local StateMod = CoreFolder and safeRequire(CoreFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\105\220\228\66\95", "\224\58\168\133\54\58\146")));
local GameplayMod = GameplayFolder and safeRequire(GameplayFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\126\87\70\248\101\138\134\18", "\107\57\54\43\157\21\230\231")));
local InputMod = GameplayFolder and safeRequire(GameplayFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\242\133\1\224\173", "\175\187\235\113\149\217\188")));
local RhythmHUDMod = GameplayFolder and safeRequire(GameplayFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\14\167\152\88\235\116\80\9\139", "\24\92\207\225\44\131\25")));
local ImprovHUDMod = GameplayFolder and safeRequire(GameplayFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\98\222\168\94\20\107\99\230\156", "\29\43\179\216\44\123")));
restoreCap();
local hub = HubUI.CreateHub({[LUAOBFUSACTOR_DECRYPT_STR_0("\154\216\45\73\142\209\47\94\169", "\44\221\185\64")]=LUAOBFUSACTOR_DECRYPT_STR_0("\43\230\82\69\51\35\230\70\91\51\50\238\69\74\127\0\243\71\77", "\19\97\135\40\63"),[LUAOBFUSACTOR_DECRYPT_STR_0("\152\89\33\40\38\62\160", "\81\206\60\83\91\79")]=HUB_VERSION,[LUAOBFUSACTOR_DECRYPT_STR_0("\105\190\217\92\46\206\72", "\196\46\203\176\18\79\163\45")]=LUAOBFUSACTOR_DECRYPT_STR_0("\155\43\123\19\42\226\199\173\32\89\11\45", "\143\216\66\30\126\68\155"),[LUAOBFUSACTOR_DECRYPT_STR_0("\142\193\30\200\202\177\211\200\164\222\4\223\192", "\129\202\168\109\171\165\195\183")]=LUAOBFUSACTOR_DECRYPT_STR_0("\41\10\34\255\134\49\212\123\93\110", "\134\66\56\87\184\190\116")});
if not hub then
	return;
end
sharedTable['__CiemnyActiveHub'] = hub;
local ACCURACY_MODES = {LUAOBFUSACTOR_DECRYPT_STR_0("\109\97\89\254\89\219\36\39\58\52\10\175\89\163\18\126\117", "\85\92\81\105\219\121\139\65"),LUAOBFUSACTOR_DECRYPT_STR_0("\209\182\87\76\104\159\206\248\16\13\37\135\179\230\21\12", "\191\157\211\48\37\28"),LUAOBFUSACTOR_DECRYPT_STR_0("\243\26\243\21\46\159\44\180\84\99\137\90\189", "\90\191\127\148\124")};
local IMPROV_STYLES = {LUAOBFUSACTOR_DECRYPT_STR_0("\90\130\44\24\104\199\29\0\113\137\41", "\119\24\231\78"),LUAOBFUSACTOR_DECRYPT_STR_0("\177\32\170\69\200\72\81\175\40\169\69\216\73\18", "\113\226\77\197\42\188\32"),LUAOBFUSACTOR_DECRYPT_STR_0("\25\30\251\167\62\86\213\167\42\19\243\178\51\25", "\213\90\118\148")};
local SOLO_MODES = {LUAOBFUSACTOR_DECRYPT_STR_0("\127\43\178\87\88\87\58", "\45\59\78\212\54"),LUAOBFUSACTOR_DECRYPT_STR_0("\39\68\138\159\146\43\163", "\144\112\54\227\235\230\78\205"),LUAOBFUSACTOR_DECRYPT_STR_0("\154\37\31\238\223\77", "\59\211\72\111\156\176")};
local DIFF_CHOICES = {{[LUAOBFUSACTOR_DECRYPT_STR_0("\98\134\225\40\66", "\77\46\231\131")]=LUAOBFUSACTOR_DECRYPT_STR_0("\155\65\162\79\250\124\191\71\178\81\165\84\250\97\184\76\181\87\189\69\190", "\32\218\52\214"),[LUAOBFUSACTOR_DECRYPT_STR_0("\103\19", "\58\46\119\81\200\145\208\37")]=LUAOBFUSACTOR_DECRYPT_STR_0("\10\185\4\131", "\86\75\236\80\204\201\221")},{[LUAOBFUSACTOR_DECRYPT_STR_0("\94\64\117\128\242", "\235\18\33\23\229\158")]=LUAOBFUSACTOR_DECRYPT_STR_0("\122\187\219\161\16\150\196\188\85\180\197\251\24\235\150\238\21\243", "\219\48\218\161"),[LUAOBFUSACTOR_DECRYPT_STR_0("\205\117", "\128\132\17\28\41\187\47")]=LUAOBFUSACTOR_DECRYPT_STR_0("\45\55\1\63\83\5", "\61\97\82\102\90")},{[LUAOBFUSACTOR_DECRYPT_STR_0("\128\47\169\78\203", "\105\204\78\203\43\167\55\126")]=LUAOBFUSACTOR_DECRYPT_STR_0("\147\163\49\10\6\11\212\94\229\226\114\75\67\65\142", "\49\197\202\67\126\115\100\167"),[LUAOBFUSACTOR_DECRYPT_STR_0("\30\95", "\62\87\59\191\73\224\54")]=LUAOBFUSACTOR_DECRYPT_STR_0("\209\11\232\221\242\13\233\198", "\169\135\98\154")},{[LUAOBFUSACTOR_DECRYPT_STR_0("\231\118\38\81\241", "\168\171\23\68\52\157\83")]=LUAOBFUSACTOR_DECRYPT_STR_0("\220\112\231\169\101\101\214\166\36\176\228", "\231\148\17\149\205\69\77"),[LUAOBFUSACTOR_DECRYPT_STR_0("\169\163", "\159\224\199\167\155\55")]=LUAOBFUSACTOR_DECRYPT_STR_0("\223\242\46\214", "\178\151\147\92")},{[LUAOBFUSACTOR_DECRYPT_STR_0("\160\252\78\55\30", "\26\236\157\44\82\114\44")]=LUAOBFUSACTOR_DECRYPT_STR_0("\3\32\193\94\56\35\208\95\35\47\193\94\106\102\132\11\122\107\156", "\59\74\78\181"),[LUAOBFUSACTOR_DECRYPT_STR_0("\12\213", "\211\69\177\58\58")]=LUAOBFUSACTOR_DECRYPT_STR_0("\146\228\106\236", "\171\215\133\25\149\137")},{[LUAOBFUSACTOR_DECRYPT_STR_0("\205\201\48\255\227", "\34\129\168\82\154\143\80\156")]=LUAOBFUSACTOR_DECRYPT_STR_0("\160\179\32\18\8\6\209\213\247\122", "\233\229\210\83\107\40\46"),[LUAOBFUSACTOR_DECRYPT_STR_0("\232\70", "\101\161\34\82\182")]=LUAOBFUSACTOR_DECRYPT_STR_0("\202\8\94\247\213\236\135\60", "\78\136\109\57\158\187\130\226")}};
local DIFF_LABELS = {};
for i = 1, #DIFF_CHOICES do
	DIFF_LABELS[i] = DIFF_CHOICES[i]['Label'];
end
local DIFF_RANK_ORDER = {LUAOBFUSACTOR_DECRYPT_STR_0("\18\58\254\244\48\59", "\145\94\95\153"),LUAOBFUSACTOR_DECRYPT_STR_0("\203\196\6\193\91\184\238\194", "\215\157\173\116\181\46"),LUAOBFUSACTOR_DECRYPT_STR_0("\29\181\153\246", "\186\85\212\235\146"),LUAOBFUSACTOR_DECRYPT_STR_0("\231\128\5\231", "\56\162\225\118\158\89\142"),LUAOBFUSACTOR_DECRYPT_STR_0("\126\0\199\166\44\214\89\23", "\184\60\101\160\207\66")};
local CHAIR_CHOICES = {{[LUAOBFUSACTOR_DECRYPT_STR_0("\29\131\126\185\61", "\220\81\226\28")]=LUAOBFUSACTOR_DECRYPT_STR_0("\50\219\155\187\197\215\22\219\194\179\203\210\7\218\177\254\235\211\90", "\167\115\181\226\155\138"),[LUAOBFUSACTOR_DECRYPT_STR_0("\203\38", "\166\130\66\135\60\27\17")]=LUAOBFUSACTOR_DECRYPT_STR_0("\101\127\250\90", "\80\36\42\174\21")}};
if (ChairsMod and (type(ChairsMod.List) == LUAOBFUSACTOR_DECRYPT_STR_0("\90\17\53\118\75", "\26\46\112\87"))) then
	for i = 1, #ChairsMod['List'] do
		local c = ChairsMod['List'][i];
		if ((type(c) == LUAOBFUSACTOR_DECRYPT_STR_0("\173\34\169\120\186", "\212\217\67\203\20\223\223\37")) and (type(c.Id) == LUAOBFUSACTOR_DECRYPT_STR_0("\169\153\186\219\180\138", "\178\218\237\200"))) then
			CHAIR_CHOICES[#CHAIR_CHOICES + 1] = {[LUAOBFUSACTOR_DECRYPT_STR_0("\154\180\228\213\186", "\176\214\213\134")]=string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\177\190\246\239\237\69\100", "\57\148\205\214\180\200\54"), tostring(c['Short'] or c['Name'] or c['Id']), tostring(c['Section'] or LUAOBFUSACTOR_DECRYPT_STR_0("\48\252\59\48", "\22\114\157\85\84"))),[LUAOBFUSACTOR_DECRYPT_STR_0("\237\207", "\200\164\171\115\164\61\150")]=c['Id']};
		end
	end
else
	local fallbackChairs = {LUAOBFUSACTOR_DECRYPT_STR_0("\159\216\55\106\188\146\209\34\97", "\227\222\148\99\37"),LUAOBFUSACTOR_DECRYPT_STR_0("\7\119\124\217\203\12\3", "\153\83\50\50\150"),LUAOBFUSACTOR_DECRYPT_STR_0("\127\87\65\53\76\250", "\45\61\22\19\124\19\203"),LUAOBFUSACTOR_DECRYPT_STR_0("\245\32\56\216\50\85\141\254\67", "\217\161\114\109\149\98\16"),LUAOBFUSACTOR_DECRYPT_STR_0("\38\18\13\81\140\81\38\31\106", "\20\114\64\88\28\220"),LUAOBFUSACTOR_DECRYPT_STR_0("\5\51\253\153\218\255\147\20\62\131", "\221\81\97\178\212\152\176"),LUAOBFUSACTOR_DECRYPT_STR_0("\233\213\40\214\41", "\122\173\135\125\155"),LUAOBFUSACTOR_DECRYPT_STR_0("\180\232\33\151\16", "\168\228\161\96\217\95\81"),LUAOBFUSACTOR_DECRYPT_STR_0("\249\240\29\111", "\55\187\177\78\60\79"),LUAOBFUSACTOR_DECRYPT_STR_0("\10\251\118\223\103\253", "\224\77\174\63\139\38\175"),LUAOBFUSACTOR_DECRYPT_STR_0("\165\98\123\11\183\114\119\28\189", "\78\228\33\56")};
	for i = 1, #fallbackChairs do
		CHAIR_CHOICES[#CHAIR_CHOICES + 1] = {[LUAOBFUSACTOR_DECRYPT_STR_0("\226\127\176\6\137", "\229\174\30\210\99")]=fallbackChairs[i],[LUAOBFUSACTOR_DECRYPT_STR_0("\50\233", "\89\123\141\230\49\141\93")]=fallbackChairs[i]};
	end
end
local CHAIR_LABELS = {};
for i = 1, #CHAIR_CHOICES do
	CHAIR_LABELS[i] = CHAIR_CHOICES[i]['Label'];
end
local VOTE_MODES = {LUAOBFUSACTOR_DECRYPT_STR_0("\192\121\249\30\4\79\224\101\182\63\31\68\244\49\190\42\17\89\231\49\213\13\3\66\186", "\42\147\17\150\108\112"),LUAOBFUSACTOR_DECRYPT_STR_0("\32\182\57\118\232\230\79\247", "\136\111\198\77\31\135"),LUAOBFUSACTOR_DECRYPT_STR_0("\45\25\179\95\178\234\87\251", "\201\98\105\199\54\221\132\119"),LUAOBFUSACTOR_DECRYPT_STR_0("\150\28\151\40\13\59\236\234", "\204\217\108\227\65\98\85"),LUAOBFUSACTOR_DECRYPT_STR_0("\108\194\251\225\35\205", "\160\62\163\149\133\76")};
local TELEPORT_SPOTS = {{[LUAOBFUSACTOR_DECRYPT_STR_0("\248\161\0\42", "\163\182\192\109\79")]=LUAOBFUSACTOR_DECRYPT_STR_0("\23\35\14\212\240\38\102\51\212\244\51\35", "\149\84\70\96\160"),[LUAOBFUSACTOR_DECRYPT_STR_0("\8\9\30", "\141\88\102\109")]=Vector3.new(0, 5.2, -10.5)},{[LUAOBFUSACTOR_DECRYPT_STR_0("\157\82\199\117", "\161\211\51\170\16\122\93\53")]=LUAOBFUSACTOR_DECRYPT_STR_0("\209\161\187\38\187\140\179\38\255\238\144\39\250\188\182", "\72\155\206\210"),[LUAOBFUSACTOR_DECRYPT_STR_0("\118\117\71", "\83\38\26\52\110")]=Vector3.new(31.5, 3.5, 1.5)},{[LUAOBFUSACTOR_DECRYPT_STR_0("\118\22\42\67", "\38\56\119\71")]=LUAOBFUSACTOR_DECRYPT_STR_0("\213\253\87\216\49\27\193\224\79\150\17\87\241\227\93", "\54\147\143\56\182\69"),[LUAOBFUSACTOR_DECRYPT_STR_0("\230\142\236", "\191\182\225\159\41")]=Vector3.new(-2, 3.2, 7.5)},{[LUAOBFUSACTOR_DECRYPT_STR_0("\5\19\37\80", "\162\75\114\72\53\235\231")]=LUAOBFUSACTOR_DECRYPT_STR_0("\186\21\116\162\113\3\128\63\75\236\74\66\160\51\81\236\84\7", "\98\236\92\36\130\51"),[LUAOBFUSACTOR_DECRYPT_STR_0("\148\22\31", "\80\196\121\108\218\37\200\213")]=Vector3.new(-33.5, 14.2, 34)},{[LUAOBFUSACTOR_DECRYPT_STR_0("\46\114\15\122", "\234\96\19\98\31\43\110")]=LUAOBFUSACTOR_DECRYPT_STR_0("\44\10\89\194\174\125\147\70\87\97\200\162\117\203\54\22\81\204\229", "\235\102\127\50\167\204\18"),[LUAOBFUSACTOR_DECRYPT_STR_0("\96\174\230", "\78\48\193\149\67\36")]=Vector3.new(-40, 3.2, 54)},{[LUAOBFUSACTOR_DECRYPT_STR_0("\30\31\141\29", "\33\80\126\224\120")]=LUAOBFUSACTOR_DECRYPT_STR_0("\197\166\16\208\78\249\165\6\202\72\172\128\2\200\80", "\60\140\200\99\164"),[LUAOBFUSACTOR_DECRYPT_STR_0("\183\251\23", "\194\231\148\100\70")]=Vector3.new(27.5, 3.2, 42.5)},{[LUAOBFUSACTOR_DECRYPT_STR_0("\104\77\204\166", "\168\38\44\161\195\150")]=LUAOBFUSACTOR_DECRYPT_STR_0("\168\253\142\122\112\231\176\86\178\249\129\121\34\236\165", "\118\224\156\226\22\80\136\214"),[LUAOBFUSACTOR_DECRYPT_STR_0("\114\225\74", "\224\34\142\57")]=Vector3.new(26.8, 3.2, 55.5)},{[LUAOBFUSACTOR_DECRYPT_STR_0("\240\166\200\216", "\110\190\199\165\189\19\145\61")]=LUAOBFUSACTOR_DECRYPT_STR_0("\238\227\114\168\175\206\212\238\101", "\167\186\139\23\136\235"),[LUAOBFUSACTOR_DECRYPT_STR_0("\42\186\155", "\109\122\213\232")]=Vector3.new(33, 3.2, 17.5)},{[LUAOBFUSACTOR_DECRYPT_STR_0("\192\246\175\53", "\80\142\151\194")]=LUAOBFUSACTOR_DECRYPT_STR_0("\39\199\121\79\6\134\81\64\12\201\101", "\44\99\166\23"),[LUAOBFUSACTOR_DECRYPT_STR_0("\76\248\58", "\196\28\151\73\86\83")]=Vector3.new(0, 3.2, 6)},{[LUAOBFUSACTOR_DECRYPT_STR_0("\221\2\36\21", "\22\147\99\73\112\226\56\120")]=LUAOBFUSACTOR_DECRYPT_STR_0("\136\103\227\246\153\177\118\231\181\191\183\122\239\230\205\143\124\236\242", "\237\216\21\130\149"),[LUAOBFUSACTOR_DECRYPT_STR_0("\178\65\76", "\62\226\46\63\63\208\169")]=Vector3.new(-64.5, 3.2, 23.5)}};
local TELEPORT_LABELS = {};
for i = 1, #TELEPORT_SPOTS do
	TELEPORT_LABELS[i] = TELEPORT_SPOTS[i]['Name'];
end
local CONFIG_SLOTS = {LUAOBFUSACTOR_DECRYPT_STR_0("\214\21\90\151\95\92", "\62\133\121\53\227\127\109\79"),LUAOBFUSACTOR_DECRYPT_STR_0("\35\24\61\225\150\252", "\194\112\116\82\149\182\206"),LUAOBFUSACTOR_DECRYPT_STR_0("\10\164\67\12\128\177", "\110\89\200\44\120\160\130"),LUAOBFUSACTOR_DECRYPT_STR_0("\152\207\68\82\3\30", "\45\203\163\43\38\35\42\91"),LUAOBFUSACTOR_DECRYPT_STR_0("\225\137\211\55\199\252", "\52\178\229\188\67\231\201")};
local CONFIG_PREFIX = LUAOBFUSACTOR_DECRYPT_STR_0("\34\72\85\9\249\69\28\43\67\67\59\244\90\36\30\82\92\11\227", "\67\65\33\48\100\151\60");
local AUTOLOAD_FILE = LUAOBFUSACTOR_DECRYPT_STR_0("\220\238\171\213\253\198\216\164\218\224\224\230\187\204\252\211\232\175\220\189\203\255\186", "\147\191\135\206\184");
local State = {[LUAOBFUSACTOR_DECRYPT_STR_0("\177\38\170\206\217\87\183\128", "\210\228\72\198\161\184\51")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\23\92\231\31\67\194\55\80\220\30", "\174\86\41\147\112\19")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\122\3\142\30\55\14\18\178\118\15\137\14\12\11\9", "\203\59\96\237\107\69\111\113")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\12\3\161\224\63\249\205\33\59\191", "\183\68\118\204\129\81\144")]=6,[LUAOBFUSACTOR_DECRYPT_STR_0("\58\164\125\237\5\133\44\164\113\247\38\145", "\226\110\205\16\132\107")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\202\214\244\214\105\228\207\228\248\79\239\229\236\208\66\224", "\33\139\163\128\185")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\118\77\16\209\103\84\5\199\103\74\5\221\67\81\7\219", "\190\55\56\100")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\120\160\40\27\0\203\250\66\156\57\13\0\234\252\88", "\147\54\207\92\126\115\131")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\43\61\60\126\6\109\37\56\33\78\8\109\30\56\58\115", "\30\109\81\85\29\109")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\211\112\71\162\24\209\232\250\88\90\176\57", "\156\159\17\52\214\86\190")]=LUAOBFUSACTOR_DECRYPT_STR_0("\153\238\180\168\167\225\186", "\220\206\143\221"),[LUAOBFUSACTOR_DECRYPT_STR_0("\167\104\57\24\241\193\194\148\114\59\56\214", "\178\230\29\77\119\184\172")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\220\179\26\9\120\238\198\170\19\23\114\209\241\166", "\152\149\222\106\123\23")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\238\41\250\76\152\210\34\243\106\177\197", "\213\189\70\150\35")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\102\88\100\26\64\67\90\7\91\80\103\59\74\70\103\1\64\91", "\104\47\53\20")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\130\89\149\19\143\10\162\88\167\29\174\2\140\66", "\111\195\44\225\124\220")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\251\78\1\122\185\136\208\73\9\112\174\130\220\94", "\203\184\38\96\19\203")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\29\122\127\71\237\49\124\112\66\203\16\119\97", "\174\89\19\25\33")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\14\7\70\65\194\151\12\61\19\86\75\211\142\13\41", "\107\79\114\50\46\151\231")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\31\167\167\36\164\54\163\197", "\160\89\198\213\73\234\89\215")]=LUAOBFUSACTOR_DECRYPT_STR_0("\97\117\184\251", "\165\40\17\212\158"),[LUAOBFUSACTOR_DECRYPT_STR_0("\196\204\28\60\16\234\205\13\28\40", "\70\133\185\104\83")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\50\74\80\47\228\11\65\65\3\205\28", "\169\100\37\36\74")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\44\134\177\68\54\136\182\85\4\165\163\92\12\136\182\121\4", "\48\96\231\194")]=-1,[LUAOBFUSACTOR_DECRYPT_STR_0("\233\79\26\34\58\212\174\138\197\109\11\40\18\212\182\172\198", "\227\168\58\110\77\121\184\207")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\90\50\171\73\144\221\122\138\117", "\197\27\92\223\32\209\187\17")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\34\74\215\244\37\77\198\254\49\80\208\254\44\81", "\155\99\63\163")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\183\223\173\130\186\143\160\208\179\159\176\129\144\194\142\131", "\228\226\177\193\237\217")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\0\181\47\227\36\191\49\242\7\160\44\242\29\180\59", "\134\84\208\67")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\39\164\148\83\4\159\131\77", "\60\115\204\230")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\203\59\248\100\211\50\249\127\240\27\255", "\16\135\90\139")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\103\123\10\60\122\92\106\91\99\21\17\87\127\125\77", "\24\52\20\102\83\46\52")]={},[LUAOBFUSACTOR_DECRYPT_STR_0("\243\46\45\47\60\212\42\36\32\32\202", "\111\164\79\65\68")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\241\216\143\213\29\250\195\220\135\232\47\230", "\138\166\185\227\190\78")]=24,[LUAOBFUSACTOR_DECRYPT_STR_0("\225\97\200\39\98\44\14\206\102\234\57", "\121\171\20\165\87\50\67")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\236\45\180\38\137\13\209\61\171\0\184\14", "\98\166\88\217\86\217")]=60,[LUAOBFUSACTOR_DECRYPT_STR_0("\223\248\127\8\136\213\226\243\83\20\139\204\217\248", "\188\150\150\25\97\230")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\244\134\92\14\5\253\245\135", "\141\186\233\63\98\108")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\215\255\32\186\39\227\227\43\190\49\222\228", "\69\145\138\76\214")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\83\218\154\157\176\27\86\192\159\166\177", "\118\16\175\233\233\223")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\168\145\38\175\225\134\91\132\146\3\186\226", "\29\235\228\85\219\142\235")]=90,[LUAOBFUSACTOR_DECRYPT_STR_0("\30\219\180\219\126\73\20\94\50\192\147\217\111", "\50\93\180\218\189\23\46\71")]=1};
local conns = {};
local uiRefs = {};
local savedBarrierState = {};
local savedPartsCollide = {};
local selfCharCached = nil;
local selfBaseParts = {};
local selfDescAddConn = nil;
local selfDescRemConn = nil;
local savedLighting = nil;
local savedCameraFov = nil;
local songDurationCache = {};
local function trackConn(c)
	if c then
		conns[#conns + 1] = c;
	end
	return c;
end
local function setStatus(modObj, txt)
	if (modObj and modObj['StatusLabel'] and not State['Unloaded']) then
		restoreCap();
		modObj['StatusLabel']['Text'] = txt;
	end
end
local function getServerNow()
	return Workspace:GetServerTimeNow();
end
local function getJudgeTime(session, serverT)
	local lead = (ClockMod and tonumber(ClockMod.Lead)) or 0;
	local audioOff = (ClockMod and tonumber(ClockMod.AudioOffset)) or 0;
	return ((serverT - session['StartTime']) + lead) - audioOff;
end
local function judgeToServerTime(session, judgeT)
	local lead = (ClockMod and tonumber(ClockMod.Lead)) or 0;
	local audioOff = (ClockMod and tonumber(ClockMod.AudioOffset)) or 0;
	return ((session['StartTime'] + judgeT) - lead) + audioOff;
end
local function callAction(actionName, payload)
	if (not ActionsMod or (type(ActionsMod.Call) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\216\177\85\79\80\213\71\208", "\40\190\196\59\44\36\188"))) then
		return {[LUAOBFUSACTOR_DECRYPT_STR_0("\51\78", "\109\92\37\188\212\154\29")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\1\253\182", "\58\100\143\196\163\81")]=LUAOBFUSACTOR_DECRYPT_STR_0("\59\65\55\170\48\71\246\78\15\76\34\181\62\64\233\15\24\78\38", "\110\122\34\67\195\95\41\133")};
	end
	if ((actionName == LUAOBFUSACTOR_DECRYPT_STR_0("\82\184\77\79\252\116\171\65\105\215\102\185", "\182\21\209\59\42")) or (actionName == LUAOBFUSACTOR_DECRYPT_STR_0("\150\83\200\20\47\141\178\67\246\30\46\172\178", "\222\215\55\165\125\65")) or (actionName == LUAOBFUSACTOR_DECRYPT_STR_0("\24\212\213\14\213\211\236\68\56", "\42\76\177\166\122\146\161\141"))) then
		return {[LUAOBFUSACTOR_DECRYPT_STR_0("\170\129", "\22\197\234\101\174\25")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\40\38\183", "\230\77\84\197\188\22\207\183")]=LUAOBFUSACTOR_DECRYPT_STR_0("\219\24\201\255\135\164\244", "\85\153\116\166\156\236\193\144")};
	end
	local ok, res = withGameCap(ActionsMod.Call, actionName, payload);
	if (ok and (type(res) == LUAOBFUSACTOR_DECRYPT_STR_0("\176\225\79\191\225", "\96\196\128\45\211\132"))) then
		return res;
	end
	return {[LUAOBFUSACTOR_DECRYPT_STR_0("\58\134", "\184\85\237\27\63\178\207\212")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\13\75\27", "\63\104\57\105")]=tostring(res)};
end
local function getProfile()
	return (StateMod and StateMod['Profile']) or nil;
end
local function getPhase()
	if (StateMod and (type(StateMod.Phase) == LUAOBFUSACTOR_DECRYPT_STR_0("\13\146\170\71\31\142\171\74", "\36\107\231\196"))) then
		local ok, p = withGameCap(StateMod.Phase);
		if (ok and (type(p) == LUAOBFUSACTOR_DECRYPT_STR_0("\78\161\176\142\83\178", "\231\61\213\194"))) then
			return p;
		end
	end
	return LUAOBFUSACTOR_DECRYPT_STR_0("\32\169\49\118", "\19\105\205\93");
end
local function getMyChair()
	if (StateMod and (type(StateMod.MyChair) == LUAOBFUSACTOR_DECRYPT_STR_0("\175\29\208\130\43\160\7\208", "\95\201\104\190\225"))) then
		local ok, chairId, entry = withGameCap(StateMod.MyChair);
		if ok then
			return chairId, entry;
		end
	end
	return nil, nil;
end
local function getMyState()
	if (StateMod and (type(StateMod.MyState) == LUAOBFUSACTOR_DECRYPT_STR_0("\169\222\207\205\187\194\206\192", "\174\207\171\161"))) then
		local ok, st = withGameCap(StateMod.MyState);
		if (ok and (type(st) == LUAOBFUSACTOR_DECRYPT_STR_0("\254\234\31\250\246\208", "\183\141\158\109\147\152"))) then
			return st;
		end
	end
	return LUAOBFUSACTOR_DECRYPT_STR_0("\13\28\226\5\41\7\229\9", "\108\76\105\134");
end
local function isEncoreOn()
	if (StateMod and (type(StateMod.EncoreOn) == LUAOBFUSACTOR_DECRYPT_STR_0("\237\208\191\226\218\226\202\191", "\174\139\165\209\129"))) then
		local ok, on = withGameCap(StateMod.EncoreOn);
		if ok then
			return on == true;
		end
	end
	return false;
end
local function isDiffUnlocked(diffId)
	if (not ProgressionMod or (type(ProgressionMod.DifficultyLock) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\165\166\236\194\210\10\127\118", "\24\195\211\130\161\166\99\16"))) then
		return true;
	end
	local prof = getProfile();
	local rep = (prof and tonumber(prof.Reputation)) or 0;
	local ok, lockRank = withGameCap(ProgressionMod.DifficultyLock, diffId, rep);
	if not ok then
		return true;
	end
	return lockRank == nil;
end
local function resolveWantedDifficulty()
	local choice = DIFF_CHOICES[State['DiffChoiceIdx']] or DIFF_CHOICES[1];
	if ((choice['Id'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\103\54\221\3", "\118\38\99\137\76\51")) and isDiffUnlocked(choice.Id)) then
		return choice['Id'];
	end
	for i = 1, #DIFF_RANK_ORDER do
		local dId = DIFF_RANK_ORDER[i];
		if isDiffUnlocked(dId) then
			return dId;
		end
	end
	return LUAOBFUSACTOR_DECRYPT_STR_0("\216\39\22\11", "\64\157\70\101\114\105");
end
local function isChairOpenInCurrentBand(chairId)
	local cur = StateMod and StateMod['Current'];
	local band = cur and cur['Band'];
	if (type(band) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\84\169\165\239\21", "\112\32\200\199\131")) then
		return true;
	end
	local roster = ((type(band.Roster) == LUAOBFUSACTOR_DECRYPT_STR_0("\56\81\94\180\198", "\66\76\48\60\216\163\203")) and band['Roster']) or {};
	local nxt = ((type(band.Next) == LUAOBFUSACTOR_DECRYPT_STR_0("\174\135\123\255\90", "\68\218\230\25\147\63\174")) and band['Next']) or {};
	local rEntry = roster[chairId];
	if (rEntry and (rEntry['UserId'] ~= LocalPlayer['UserId'])) then
		return false;
	end
	local nEntry = nxt[chairId];
	if (nEntry and (nEntry['UserId'] ~= LocalPlayer['UserId'])) then
		return false;
	end
	return true;
end
local function estimateSongDuration(songId)
	if (type(songId) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\190\62\65\69\184\170", "\214\205\74\51\44")) then
		return 9999;
	end
	if songDurationCache[songId] then
		return songDurationCache[songId];
	end
	local song = SongsMod and SongsMod['ById'] and SongsMod['ById'][songId];
	if not song then
		return 9999;
	end
	local dur = 9999;
	if ((type(song.Duration) == LUAOBFUSACTOR_DECRYPT_STR_0("\244\89\239\254\114\232", "\23\154\44\130\156")) and (song['Duration'] > 0)) then
		dur = song['Duration'];
	elseif (ArrangerMod and (type(ArrangerMod.Plan) == LUAOBFUSACTOR_DECRYPT_STR_0("\23\179\163\173\34\26\30\168", "\115\113\198\205\206\86"))) then
		local ok, plan = withGameCap(ArrangerMod.Plan, song);
		if (ok and (type(plan) == LUAOBFUSACTOR_DECRYPT_STR_0("\144\86\252\86\129", "\58\228\55\158")) and (type(plan.EndBeat) == LUAOBFUSACTOR_DECRYPT_STR_0("\186\156\221\44\57\191", "\85\212\233\176\78\92\205")) and (type(plan.SecPerBeat) == LUAOBFUSACTOR_DECRYPT_STR_0("\68\77\133\224\79\74", "\130\42\56\232"))) then
			dur = plan['EndBeat'] * plan['SecPerBeat'];
		end
	end
	songDurationCache[songId] = dur;
	return dur;
end
local function applyBarriers(unlock)
	for _, folderName in ipairs({LUAOBFUSACTOR_DECRYPT_STR_0("\192\151\23\220\118\22\218\151\37\241\82\54\239\167", "\95\138\213\68\131\32"),LUAOBFUSACTOR_DECRYPT_STR_0("\0\10\146\124\69\62\41\166\70\84\43\58\179\74\115\56", "\22\74\72\193\35")}) do
		local folder = Workspace:FindFirstChild(folderName);
		if folder then
			for _, inst in ipairs(folder:GetDescendants()) do
				if inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\14\120\247\93\28\120\246\76", "\56\76\25\132")) then
					if unlock then
						if (savedBarrierState[inst] == nil) then
							savedBarrierState[inst] = {inst['CanCollide'],inst['CanTouch'],inst['CanQuery']};
						end
						inst['CanCollide'] = false;
					elseif (savedBarrierState[inst] ~= nil) then
						local st = savedBarrierState[inst];
						inst['CanCollide'] = st[1];
						inst['CanTouch'] = st[2];
						inst['CanQuery'] = st[3];
						savedBarrierState[inst] = nil;
					end
				end
			end
		end
	end
	if not unlock then
		for inst, st in pairs(savedBarrierState) do
			if (inst and inst['Parent']) then
				pcall(function()
					inst['CanCollide'] = st[1];
					inst['CanTouch'] = st[2];
					inst['CanQuery'] = st[3];
				end);
			end
			savedBarrierState[inst] = nil;
		end
	end
end
local function teleportToClubSpot(pos)
	local ch = LocalPlayer['Character'];
	local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\118\212\166\39\193\81\200\175\20\192\81\213\155\39\221\74", "\175\62\161\203\70"));
	local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\20\200\206\18\59\51\212\199", "\85\92\189\163\115"));
	if not hrp then
		return false;
	end
	if (hum and hum['Sit']) then
		hum['Sit'] = false;
		task.wait(0.06);
	end
	hrp['AssemblyLinearVelocity'] = Vector3['zero'];
	hrp['CFrame'] = CFrame.new(pos);
	return true;
end
local function applyFullbright(on)
	if on then
		if not savedLighting then
			savedLighting = {[LUAOBFUSACTOR_DECRYPT_STR_0("\11\190\57\63\33\184\62\61\58\191", "\88\73\204\80")]=Lighting['Brightness'],[LUAOBFUSACTOR_DECRYPT_STR_0("\13\143\31\69\34\238\39\142\21", "\186\78\227\112\38\73")]=Lighting['ClockTime'],[LUAOBFUSACTOR_DECRYPT_STR_0("\218\88\250\112\93\126", "\26\156\55\157\53\51")]=Lighting['FogEnd'],[LUAOBFUSACTOR_DECRYPT_STR_0("\171\212\25\219\185\92\191\208\23\221\183\71\159", "\48\236\184\118\185\216")]=Lighting['GlobalShadows'],[LUAOBFUSACTOR_DECRYPT_STR_0("\196\176\85\57\202\58\241", "\84\133\221\55\80\175")]=Lighting['Ambient'],[LUAOBFUSACTOR_DECRYPT_STR_0("\146\242\48\162\200\83\175\198\41\164\206\89\179\243", "\60\221\135\68\198\167")]=Lighting['OutdoorAmbient']};
		end
		Lighting['Brightness'] = 2.2;
		Lighting['ClockTime'] = 14;
		Lighting['FogEnd'] = 100000;
		Lighting['GlobalShadows'] = false;
		Lighting['Ambient'] = Color3.fromRGB(200, 200, 210);
		Lighting['OutdoorAmbient'] = Color3.fromRGB(200, 200, 210);
	elseif savedLighting then
		Lighting['Brightness'] = savedLighting['Brightness'];
		Lighting['ClockTime'] = savedLighting['ClockTime'];
		Lighting['FogEnd'] = savedLighting['FogEnd'];
		Lighting['GlobalShadows'] = savedLighting['GlobalShadows'];
		Lighting['Ambient'] = savedLighting['Ambient'];
		Lighting['OutdoorAmbient'] = savedLighting['OutdoorAmbient'];
		savedLighting = nil;
	end
end
local EXPRESSIVE_RELEASE_EARLY = {[LUAOBFUSACTOR_DECRYPT_STR_0("\200\188\244\143", "\185\142\221\152\227\34")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\124\202\94\238", "\151\56\165\55\154\35\83")]=true};
local rhythmState = {[LUAOBFUSACTOR_DECRYPT_STR_0("\178\86\11\220\165\69", "\142\192\35\101")]=nil,[LUAOBFUSACTOR_DECRYPT_STR_0("\197\125\44\166\243\190\169\16", "\118\182\21\73\195\135\236\204")]=nil,[LUAOBFUSACTOR_DECRYPT_STR_0("\11\41\8\83\11\31", "\157\104\92\122\32\100\109")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\172\160\201\217\56\51\158", "\203\195\198\175\170\93\71\237")]={},[LUAOBFUSACTOR_DECRYPT_STR_0("\34\74\48\208\121\20\240\42", "\156\78\43\94\181\49\113")]={},[LUAOBFUSACTOR_DECRYPT_STR_0("\116\228\205\160\0\113\124\126\237\197\176\14", "\25\18\136\164\195\107\35")]={}};
local function isInputLaneDown(modeStr, lane)
	if (not InputMod or (type(InputMod.IsDown) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\238\56\167\76\102\181\206\182", "\216\136\77\201\47\18\220\161"))) then
		return false;
	end
	local ok, down = withGameCap(InputMod.IsDown, modeStr, lane);
	return ok and (down == true);
end
local function releaseAllAutoLanes()
	if not InputMod then
		return;
	end
	local nowSrv = getServerNow();
	for lane = 1, 4 do
		if (rhythmState['laneHeld'][lane] or rhythmState['flickRelease'][lane] or isInputLaneDown(LUAOBFUSACTOR_DECRYPT_STR_0("\31\228\50\206\0\209", "\226\77\140\75\186\104\188"), lane)) then
			withGameCap(InputMod.Release, LUAOBFUSACTOR_DECRYPT_STR_0("\139\198\201\43\71\180", "\47\217\174\176\95"), lane, nowSrv);
		end
		rhythmState['laneHeld'][lane] = nil;
		rhythmState['flickRelease'][lane] = nil;
	end
	for lane = 1, 8 do
		if isInputLaneDown(LUAOBFUSACTOR_DECRYPT_STR_0("\145\208\102\16\189\66", "\70\216\189\22\98\210\52\24"), lane) then
			withGameCap(InputMod.Release, LUAOBFUSACTOR_DECRYPT_STR_0("\243\210\179\149\220\204", "\179\186\191\195\231"), lane, nowSrv);
		end
	end
end
local function computeNoteJitterSec(noteIdx)
	local cached = rhythmState['offsets'][noteIdx];
	if (cached ~= nil) then
		return cached;
	end
	local biasSec = (tonumber(State.TimingBiasMs) or 0) / 1000;
	local jitMs = math.clamp(tonumber(State.HumanizeMs) or 6, 0, 22);
	local tri = ((math.random() - 0.5) + (math.random() - 0.5)) * jitMs;
	local offsetSec = biasSec + (tri / 1000);
	local modeIdx = State['AccuracyModeIdx'];
	if (modeIdx == 1) then
		offsetSec = math.clamp(offsetSec, -0.025, 0.025);
	elseif (modeIdx == 2) then
		if (math.random(1, 100) <= 6) then
			local sign = ((math.random(0, 1) == 0) and -1) or 1;
			offsetSec = sign * (0.038 + (math.random() * 0.012));
		else
			offsetSec = math.clamp(offsetSec, -0.024, 0.024);
		end
	elseif (math.random(1, 100) <= 16) then
		local sign = ((math.random(0, 1) == 0) and -1) or 1;
		offsetSec = sign * (0.038 + (math.random() * 0.016));
	else
		offsetSec = math.clamp(offsetSec, -0.026, 0.026);
	end
	rhythmState['offsets'][noteIdx] = offsetSec;
	return offsetSec;
end
local function findNextSameLaneTime(notes, fromIdx, lane)
	local limit = math.min(#notes, fromIdx + 24);
	for j = fromIdx + 1, limit do
		local nj = notes[j];
		if (nj and (nj['Lane'] == lane)) then
			return nj['T'];
		end
	end
	return nil;
end
local function getActiveGameplayRun()
	if not GameplayMod then
		return nil, nil;
	end
	local live = GameplayMod['Live'];
	if (live and live['Run'] and not live['Run']['Ended']) then
		return live['Run'], live['FromT'];
	end
	if State['AutoPlayPractice'] then
		local loc = GameplayMod['Local'];
		if (loc and (loc['Kind'] == LUAOBFUSACTOR_DECRYPT_STR_0("\201\45\25\231\237\54\27\225", "\132\153\95\120")) and loc['Run'] and not loc['Run']['Ended']) then
			local loopFrom = (loc['Loop'] and loc['Loop']['FromT']) or nil;
			return loc['Run'], loopFrom;
		end
	end
	return nil, nil;
end
local function syncRhythmRun(run, fromT, nowJudge)
	local sheet = run['Sheet'];
	if (not sheet or (type(sheet.Notes) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\165\179\12\33\242", "\192\209\210\110\77\151\186"))) then
		return nil;
	end
	if ((rhythmState['runRef'] ~= run) or (rhythmState['sheetRef'] ~= sheet)) then
		if (rhythmState['runRef'] ~= run) then
			releaseAllAutoLanes();
		end
		rhythmState['runRef'] = run;
		rhythmState['sheetRef'] = sheet;
		table.clear(rhythmState.offsets);
		local notes = sheet['Notes'];
		local minT = math.max(nowJudge - 0.03, tonumber(fromT) or -1000000000);
		local startIdx = #notes + 1;
		for i = 1, #notes do
			if (notes[i]['T'] >= (minT - 9.999999747378752E-06)) then
				startIdx = i;
				break;
			end
		end
		rhythmState['cursor'] = startIdx;
	end
	return sheet['Notes'];
end
local function stepRhythmAutoplay()
	if (not State['AutoPlayOn'] or State['Unloaded'] or not InputMod) then
		if (rhythmState['runRef'] ~= nil) then
			releaseAllAutoLanes();
			rhythmState['runRef'] = nil;
			rhythmState['sheetRef'] = nil;
		end
		return;
	end
	local run, fromT = getActiveGameplayRun();
	if (not run or not run['Session']) then
		if (rhythmState['runRef'] ~= nil) then
			releaseAllAutoLanes();
			rhythmState['runRef'] = nil;
			rhythmState['sheetRef'] = nil;
		end
		return;
	end
	local nowSrv = getServerNow();
	local nowJudge = getJudgeTime(run.Session, nowSrv);
	local notes = syncRhythmRun(run, fromT, nowJudge);
	if not notes then
		return;
	end
	for fLane = 1, 4 do
		local fRelT = rhythmState['flickRelease'][fLane];
		if (fRelT and (nowJudge >= fRelT)) then
			rhythmState['flickRelease'][fLane] = nil;
			if not rhythmState['laneHeld'][fLane] then
				withGameCap(InputMod.Release, LUAOBFUSACTOR_DECRYPT_STR_0("\210\11\59\253\247\201", "\164\128\99\66\137\159"), fLane, judgeToServerTime(run.Session, fRelT));
			end
		end
	end
	for lane = 1, 4 do
		local st = rhythmState['laneHeld'][lane];
		if st then
			if (State['AutoHoldAndFlick'] and st['flickLane'] and st['flickT'] and not st['flickDone'] and (st['expr'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\54\128\235\172\1\157\230", "\222\96\233\137"))) then
				local targetFlickT = st['flickT'] + 0.004;
				if (nowJudge >= targetFlickT) then
					st['flickDone'] = true;
					local flickSrvT = judgeToServerTime(run.Session, targetFlickT);
					local fLane = st['flickLane'];
					if ((fLane >= 1) and (fLane <= 4) and (fLane ~= lane) and not rhythmState['laneHeld'][fLane]) then
						if rhythmState['flickRelease'][fLane] then
							withGameCap(InputMod.Release, LUAOBFUSACTOR_DECRYPT_STR_0("\139\187\190\11\128\254", "\144\217\211\199\127\232\147"), fLane, flickSrvT - 0.005);
						end
						withGameCap(InputMod.Press, LUAOBFUSACTOR_DECRYPT_STR_0("\202\39\39\60\221\72", "\36\152\79\94\72\181\37\98"), fLane, flickSrvT);
						rhythmState['flickRelease'][fLane] = targetFlickT + 0.028;
					elseif (RhythmHUDMod and (type(RhythmHUDMod.Swipe) == LUAOBFUSACTOR_DECRYPT_STR_0("\209\205\73\60\195\209\72\49", "\95\183\184\39"))) then
						withGameCap(RhythmHUDMod.Swipe, lane, flickSrvT);
					end
					State['FlicksHitSession'] = State['FlicksHitSession'] + 1;
					State['LastNoteInfo'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\240\44\167\10\17\132\79\235\19\162\34", "\98\213\95\135\70\52\224"), tostring(st['expr'] or LUAOBFUSACTOR_DECRYPT_STR_0("\216\175\192\116\95", "\52\158\195\169\23")), lane, tonumber(fLane) or lane);
					if EXPRESSIVE_RELEASE_EARLY[st['expr'] or ""] then
						st['releaseT'] = math.min(st.releaseT, nowJudge + 0.014);
					end
				end
			end
			if (nowJudge >= st['releaseT']) then
				local relSrvT = judgeToServerTime(run.Session, st.releaseT);
				rhythmState['laneHeld'][lane] = nil;
				withGameCap(InputMod.Release, LUAOBFUSACTOR_DECRYPT_STR_0("\72\180\43\96\142\56", "\235\26\220\82\20\230\85\27"), lane, relSrvT);
			end
		end
	end
	local totalNotes = #notes;
	while rhythmState['cursor'] <= totalNotes do
		local idx = rhythmState['cursor'];
		local note = notes[idx];
		if not note then
			rhythmState['cursor'] = idx + 1;
		elseif (fromT and (note['T'] < (fromT - 9.999999747378752E-06))) then
			rhythmState['cursor'] = idx + 1;
		else
			local jitSec = computeNoteJitterSec(idx);
			local hitJudgeT = note['T'] + jitSec;
			if (nowJudge < hitJudgeT) then
				break;
			end
			rhythmState['cursor'] = idx + 1;
			if (nowJudge <= (note['T'] + 0.125)) then
				local lane = note['Lane'];
				if ((type(lane) == LUAOBFUSACTOR_DECRYPT_STR_0("\134\180\228\192\113\154", "\20\232\193\137\162")) and (lane >= 1) and (lane <= 4)) then
					local pressSrvT = judgeToServerTime(run.Session, hitJudgeT);
					if (rhythmState['laneHeld'][lane] or rhythmState['flickRelease'][lane] or isInputLaneDown(LUAOBFUSACTOR_DECRYPT_STR_0("\16\215\220\178\239\129", "\17\66\191\165\198\135\236\119"), lane)) then
						local preRelSrvT = math.min(nowSrv, pressSrvT - 0.007);
						withGameCap(InputMod.Release, LUAOBFUSACTOR_DECRYPT_STR_0("\61\167\183\7\247\229", "\177\111\207\206\115\159\136\140"), lane, preRelSrvT);
						rhythmState['laneHeld'][lane] = nil;
						rhythmState['flickRelease'][lane] = nil;
					end
					withGameCap(InputMod.Press, LUAOBFUSACTOR_DECRYPT_STR_0("\55\129\9\0\220\66", "\63\101\233\112\116\180\47"), lane, pressSrvT);
					State['NotesHitSession'] = State['NotesHitSession'] + 1;
					local holdDur = (State['AutoHoldAndFlick'] and tonumber(note.Hold)) or 0;
					local nextSameT = findNextSameLaneTime(notes, idx, lane);
					if (holdDur > 0) then
						local fullEndT = note['T'] + holdDur + 0.004;
						if (nextSameT and ((nextSameT - 0.014) < fullEndT)) then
							fullEndT = math.max(hitJudgeT + 0.02, nextSameT - 0.014);
						end
						rhythmState['laneHeld'][lane] = {[LUAOBFUSACTOR_DECRYPT_STR_0("\209\62\225\23\249\37\198\15", "\86\163\91\141\114\152")]=fullEndT,[LUAOBFUSACTOR_DECRYPT_STR_0("\90\24\92\124\54\87", "\90\51\107\20\19")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\139\252\140\236\54\161\241\139\234", "\93\237\144\229\143")]=note['Flick'],[LUAOBFUSACTOR_DECRYPT_STR_0("\19\250\249\26\0\114", "\38\117\150\144\121\107")]=note['FlickT'],[LUAOBFUSACTOR_DECRYPT_STR_0("\40\163\254\40", "\90\77\219\142")]=note['Expr'],[LUAOBFUSACTOR_DECRYPT_STR_0("\224\8\40\58\71\35\117\232\1", "\26\134\100\65\89\44\103")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\255\236\36\38\141\245\251", "\196\145\131\80\67")]=idx};
						State['LastNoteInfo'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\54\191\10\12\88\196\91\180\70\64\93\166\76\182\21\77\11\161", "\136\126\208\102\104\120"), lane, holdDur, (note['Expr'] and (" " .. tostring(note.Expr))) or "");
					else
						local tapRelT = hitJudgeT + 0.044;
						if (nextSameT and ((nextSameT - 0.015) < tapRelT)) then
							tapRelT = math.max(hitJudgeT + 0.01, nextSameT - 0.015);
						end
						rhythmState['laneHeld'][lane] = {[LUAOBFUSACTOR_DECRYPT_STR_0("\106\143\194\70\174\65\56\101", "\49\24\234\174\35\207\50\93")]=tapRelT,[LUAOBFUSACTOR_DECRYPT_STR_0("\5\225\213\135\125\8", "\17\108\146\157\232")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\69\204\0\232\6\172\83", "\200\43\163\116\141\79")]=idx};
						State['LastNoteInfo'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\139\55\45\195\156\177\231\255\126\120\200\180\249\240\246", "\131\223\86\93\227\208\148"), lane, math.floor((jitSec * 1000) + 0.5));
					end
				end
			end
		end
	end
end
local improvState = {[LUAOBFUSACTOR_DECRYPT_STR_0("\226\70\162\191\11\176\207\68\184\179", "\213\131\37\214\214\125")]=nil,[LUAOBFUSACTOR_DECRYPT_STR_0("\52\46\41\186\224\53\46\15\170\229\33\46\17", "\129\70\75\69\223")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\72\206\235\253\82\224\82\206\217\252\120\232\67\255", "\143\38\171\147\137\28")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\211\151\171\192\0\226\216\213\174\184\253\6", "\180\176\226\217\147\99\131")]=4,[LUAOBFUSACTOR_DECRYPT_STR_0("\215\176\61", "\103\179\217\79")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\90\191\14\212\82\137\144\94\178\12", "\195\42\215\124\181\33\236")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\31\76\57\12\32\254", "\152\109\57\87\94\69")]=nil};
local function findOpenImprovWindow(run, nowJudge)
	local wins = run and run['Windows'];
	if ((type(wins) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\237\214\8\175\187", "\200\153\183\106\195\222\178\52")) or (#wins == 0)) then
		return nil;
	end
	for i = 1, #wins do
		local w = wins[i];
		if ((type(w) == LUAOBFUSACTOR_DECRYPT_STR_0("\38\226\138\49\76", "\58\82\131\232\93\41")) and (type(w.StartT) == LUAOBFUSACTOR_DECRYPT_STR_0("\141\66\221\23\88\45", "\95\227\55\176\117\61")) and (type(w.EndT) == LUAOBFUSACTOR_DECRYPT_STR_0("\22\107\46\73\174\10", "\203\120\30\67\43"))) then
			if ((nowJudge >= (w['StartT'] + 0.04)) and (nowJudge <= (w['EndT'] - 0.1))) then
				if (w['Role'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\221\44\94\251\220\255", "\185\145\69\45\143")) then
					return w;
				end
			end
		end
	end
	return nil;
end
local function stepImprovAutoplay()
	if (not State['AutoImprovOn'] or State['Unloaded'] or not InputMod) then
		if improvState['activeLane'] then
			withGameCap(InputMod.Release, LUAOBFUSACTOR_DECRYPT_STR_0("\163\18\9\180\211\156", "\188\234\127\121\198"), improvState.activeLane, getServerNow());
			improvState['activeLane'] = nil;
		end
		return;
	end
	local run = getActiveGameplayRun();
	if (not run or not run['Session']) then
		if improvState['activeLane'] then
			withGameCap(InputMod.Release, LUAOBFUSACTOR_DECRYPT_STR_0("\17\63\3\145\55\36", "\227\88\82\115"), improvState.activeLane, getServerNow());
			improvState['activeLane'] = nil;
		end
		improvState['runRef'] = nil;
		return;
	end
	if (improvState['runRef'] ~= run) then
		improvState['runRef'] = run;
		improvState['activeLane'] = nil;
		improvState['nextNoteJudgeT'] = 0;
		improvState['releaseJudgeT'] = 0;
		improvState['curScaleLane'] = 4;
		improvState['phraseStep'] = 0;
	end
	local nowSrv = getServerNow();
	local nowJudge = getJudgeTime(run.Session, nowSrv);
	if (improvState['activeLane'] and (nowJudge >= improvState['releaseJudgeT'])) then
		local prev = improvState['activeLane'];
		improvState['activeLane'] = nil;
		withGameCap(InputMod.Release, LUAOBFUSACTOR_DECRYPT_STR_0("\106\18\170\181\13\101", "\19\35\127\218\199\98"), prev, nowSrv);
	end
	local win = findOpenImprovWindow(run, nowJudge);
	if not win then
		if improvState['activeLane'] then
			local prev = improvState['activeLane'];
			improvState['activeLane'] = nil;
			withGameCap(InputMod.Release, LUAOBFUSACTOR_DECRYPT_STR_0("\53\246\26\240\19\237", "\130\124\155\106"), prev, nowSrv);
		end
		return;
	end
	if (ImprovHUDMod and (type(ImprovHUDMod.IsShown) == LUAOBFUSACTOR_DECRYPT_STR_0("\211\222\248\172\183\255\115\177", "\223\181\171\150\207\195\150\28"))) then
		local okShown, shown = withGameCap(ImprovHUDMod.IsShown);
		if (okShown and not shown and (InputMod['Mode'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\101\55\243\188\6\90", "\105\44\90\131\206"))) then
			return;
		end
	end
	if (nowJudge < improvState['nextNoteJudgeT']) then
		return;
	end
	if improvState['activeLane'] then
		local prev = improvState['activeLane'];
		improvState['activeLane'] = nil;
		withGameCap(InputMod.Release, LUAOBFUSACTOR_DECRYPT_STR_0("\214\237\162\171\7\40", "\94\159\128\210\217\104"), prev, nowSrv - 0.004);
	end
	local spb = (run['Plan'] and tonumber(run['Plan'].SecPerBeat)) or 0.45;
	spb = math.clamp(spb, 0.22, 0.85);
	improvState['phraseStep'] = improvState['phraseStep'] + 1;
	local styleIdx = State['ImprovStyleIdx'];
	local stepDur = spb * 0.5;
	local delta = improvState['dir'];
	if (styleIdx == 1) then
		if ((improvState['phraseStep'] % 7) == 0) then
			improvState['nextNoteJudgeT'] = nowJudge + (spb * 0.75);
			improvState['dir'] = -improvState['dir'];
			return;
		end
		stepDur = (((improvState['phraseStep'] % 2) == 1) and (spb * 0.62)) or (spb * 0.38);
		if (math.random(1, 4) == 1) then
			delta = improvState['dir'] * 2;
		end
	elseif (styleIdx == 2) then
		if ((improvState['phraseStep'] % 6) == 0) then
			improvState['nextNoteJudgeT'] = nowJudge + (spb * 0.9);
			return;
		end
		stepDur = (((improvState['phraseStep'] % 3) == 0) and (spb * 0.95)) or (spb * 0.55);
		if (math.random(1, 3) == 1) then
			improvState['dir'] = -improvState['dir'];
			delta = improvState['dir'];
		end
	else
		if ((improvState['phraseStep'] % 8) == 0) then
			improvState['nextNoteJudgeT'] = nowJudge + (spb * 0.65);
			improvState['dir'] = -improvState['dir'];
			return;
		end
		stepDur = spb * 0.46;
		delta = improvState['dir'] * 2;
	end
	local nextLane = improvState['curScaleLane'] + delta;
	if (nextLane > 8) then
		improvState['dir'] = -1;
		nextLane = 7;
	elseif (nextLane < 1) then
		improvState['dir'] = 1;
		nextLane = 2;
	end
	improvState['curScaleLane'] = math.clamp(nextLane, 1, 8);
	local holdLen = math.min(stepDur * 0.78, math.max(0.09, (win['EndT'] - nowJudge) - 0.08));
	withGameCap(InputMod.Press, LUAOBFUSACTOR_DECRYPT_STR_0("\121\244\22\173\80\105", "\26\48\153\102\223\63\31\153"), improvState.curScaleLane, nowSrv);
	improvState['activeLane'] = improvState['curScaleLane'];
	improvState['releaseJudgeT'] = nowJudge + holdLen;
	improvState['nextNoteJudgeT'] = nowJudge + stepDur;
	State['ImprovNotesSession'] = State['ImprovNotesSession'] + 1;
end
local autoTab = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\35\85\249\252\66\112\225\242\27", "\147\98\32\141"), "A");
local farmTab = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\57\86\247\197\70\112\74\10\78", "\43\120\35\131\170\102\54"), "F");
local clubTab = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\119\20\136\161\161\240\194\20\37\139\163\167", "\228\52\102\231\214\197\208"), "C");
local playerTab = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\46\236\116\211\239\153", "\182\126\128\21\170\138\235\121"), "P");
local configTab = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\168\213\59\224\143\20\112\64\203\242\32\228", "\102\235\186\85\134\230\115\80"), "H");
local rhythmMod = hub:CreateModuleCard(autoTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\121\13\51\90", "\66\55\108\94\63\18\180")]=LUAOBFUSACTOR_DECRYPT_STR_0("\38\133\156\35\47\84\84\172\144\35\40\20\36\129\132\46\34\75", "\57\116\237\229\87\71"),[LUAOBFUSACTOR_DECRYPT_STR_0("\142\180\254\228", "\39\202\209\141\135\23\142")]=LUAOBFUSACTOR_DECRYPT_STR_0("\220\38\12\25\127\235\254\53\12\74\1\240\250\54\29\74\60\247\235\54\73\26\62\249\230\54\27\74\37\241\235\59\73\2\39\245\254\61\73\58\55\234\249\54\10\30\114\242\246\39\29\15\32\180\191\59\6\6\54\235\191\117\73\15\42\232\237\54\26\25\59\238\250\115\15\6\59\251\244\32", "\152\159\83\105\106\82"),[LUAOBFUSACTOR_DECRYPT_STR_0("\169\199\66\193\221\93\149\211\66", "\60\225\166\49\146\169")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\6\16\38\62\8\6\35\45\59\43\21\18\60", "\103\79\126\79\74\97")]=LUAOBFUSACTOR_DECRYPT_STR_0("\147\123\223\118", "\122\218\31\179\19\62"),[LUAOBFUSACTOR_DECRYPT_STR_0("\150\206\221\192\199\165\64\183", "\37\211\182\173\161\169\193")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\222\52\68\205\33\122\181\216\52", "\217\151\90\45\185\72\27")]=State['AutoPlayOn'],[LUAOBFUSACTOR_DECRYPT_STR_0("\236\114\196\26\87\205\123\226\22", "\54\163\28\135\114")]=function(v)
	State['AutoPlayOn'] = v;
	if not v then
		releaseAllAutoLanes();
	end
end});
uiRefs['AutoPlayOn'] = rhythmMod;
uiRefs['AccuracyModeIdx'] = rhythmMod:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\9\216\94\151\92\126\43\194\29\178\92\112\46\210\81\135", "\31\72\187\61\226\46"), ACCURACY_MODES, State.AccuracyModeIdx, function(idx)
	State['AccuracyModeIdx'] = idx;
	table.clear(rhythmState.offsets);
end);
uiRefs['HumanizeMs'] = rhythmMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\235\19\78\211\73\119\62\198\70\105\219\83\106\33\209\70\11\153\10\115\55\138", "\68\163\102\35\178\39\30"), 0, 22, State.HumanizeMs, function(v)
	State['HumanizeMs'] = v;
	table.clear(rhythmState.offsets);
end);
uiRefs['TimingBiasMs'] = rhythmMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\138\121\215\206\13\178\195\51\183\113\201\135\75\184\144\88", "\113\222\16\186\167\99\213\227"), -20, 20, State.TimingBiasMs, function(v)
	State['TimingBiasMs'] = v;
	table.clear(rhythmState.offsets);
end);
uiRefs['AutoHoldAndFlick'] = rhythmMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\15\27\239\249\110\38\244\250\42\78\200\227\61\26\250\255\32\78\189\182\8\2\242\245\37\29\187\190\8\15\247\250\97\42\244\255\58\65\217\243\32\10\180\209\34\7\232\229\103", "\150\78\110\155"), State.AutoHoldAndFlick, function(v)
	State['AutoHoldAndFlick'] = v;
end);
uiRefs['AutoPlayPractice'] = rhythmMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\164\201\52\238\228\63\170\84\138\136\23\237\165\7\255\73\139\133\23\243\165\29\171\73\134\192\103\211\171\17\178", "\32\229\165\71\129\196\126\223"), State.AutoPlayPractice, function(v)
	State['AutoPlayPractice'] = v;
end);
local improvMod = hub:CreateModuleCard(autoTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\237\136\201\132", "\181\163\233\164\225\225")]=LUAOBFUSACTOR_DECRYPT_STR_0("\113\158\42\120\16\162\51\103\66\132\40\55\22\203\13\120\92\132\55\100\68", "\23\48\235\94"),[LUAOBFUSACTOR_DECRYPT_STR_0("\88\223\203\94", "\178\28\186\184\61\55\83")]=LUAOBFUSACTOR_DECRYPT_STR_0("\244\193\70\37\225\78\173\137\193\70\50\247\78\246\204\194\85\56\191\15\226\197\223\66\124\248\15\239\222\141\84\51\254\1\230\132\139\7\56\231\11\225\132\217\82\46\252\29\181\197\216\83\51\255\15\225\205\206\70\48\254\23", "\149\164\173\39\92\146\110"),[LUAOBFUSACTOR_DECRYPT_STR_0("\219\38\3\44\14\26\231\50\3", "\123\147\71\112\127\122")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\229\195\139\101\79\205\193\177\101\71\216\216\145", "\38\172\173\226\17")]=LUAOBFUSACTOR_DECRYPT_STR_0("\127\20\45\235\84", "\143\45\113\76"),[LUAOBFUSACTOR_DECRYPT_STR_0("\157\160\12\61\182\188\25\56", "\92\216\216\124")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\114\60\165\84\244\90\62\131\78", "\157\59\82\204\32")]=State['AutoImprovOn'],[LUAOBFUSACTOR_DECRYPT_STR_0("\23\48\192\242\232\228\212\180\60", "\209\88\94\131\154\137\138\179")]=function(v)
	State['AutoImprovOn'] = v;
	if (not v and improvState['activeLane'] and InputMod) then
		withGameCap(InputMod.Release, LUAOBFUSACTOR_DECRYPT_STR_0("\1\172\212\110\17\53", "\66\72\193\164\28\126\67\81"), improvState.activeLane, getServerNow());
		improvState['activeLane'] = nil;
	end
end});
uiRefs['AutoImprovOn'] = improvMod;
uiRefs['ImprovStyleIdx'] = improvMod:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\206\33\184\74\41\96\238\63\169\76\47\121\233\108\155\76\63\122\226", "\22\135\76\200\56\70"), IMPROV_STYLES, State.ImprovStyleIdx, function(idx)
	State['ImprovStyleIdx'] = idx;
end);
uiRefs['SoloModeIdx'] = improvMod:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\190\63\244\43\29\204\130\52\253\100\109\243\136\54\253\54\88\239\142\53", "\129\237\80\152\68\61"), SOLO_MODES, State.SoloModeIdx, function(idx)
	State['SoloModeIdx'] = idx;
end);
improvMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\112\184\20\255\5\87\107\94\164\11\179\49\24\92\84\232\16\252\92\36\93\67\190\1\225", "\56\49\200\100\147\124\119"), LUAOBFUSACTOR_DECRYPT_STR_0("\237\46\175\252\213", "\144\172\94\223"), function()
	local modeStr = SOLO_MODES[State['SoloModeIdx']] or LUAOBFUSACTOR_DECRYPT_STR_0("\0\10\164\70\49\3\182", "\39\68\111\194");
	local res = callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\229\169\235\200\84\184\210\163", "\215\182\198\135\167\25"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\128\70\238\77", "\40\237\41\138")]=modeStr});
	setStatus(improvMod, (res['ok'] and (LUAOBFUSACTOR_DECRYPT_STR_0("\244\123\246\247\103\200\112\255\162\10", "\42\167\20\154\152") .. modeStr)) or (LUAOBFUSACTOR_DECRYPT_STR_0("\121\241\174\77\92\46\78\251\248\2", "\65\42\158\194\34\17") .. tostring(res['err'] or LUAOBFUSACTOR_DECRYPT_STR_0("\63\53\64", "\142\122\71\50\108\77\141\123"))));
end);
local farmMod = hub:CreateModuleCard(farmTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\59\163\242\29", "\91\117\194\159\120")]=LUAOBFUSACTOR_DECRYPT_STR_0("\56\28\48\28\117\210\44\27\20\44\88\115\177\7\27\14\54\88\19\240\54\23", "\68\122\125\94\120\85\145"),[LUAOBFUSACTOR_DECRYPT_STR_0("\51\25\220\93", "\218\119\124\175\62\168\185")]=LUAOBFUSACTOR_DECRYPT_STR_0("\132\229\92\203\232\250\71\205\171\227\8\203\181\245\70\132\170\226\8\199\173\255\91\193\171\176\75\204\164\249\90\136\229\251\77\193\181\227\8\215\160\241\92\132\227\176\68\203\166\251\91\132\173\249\79\204\160\227\92\132\176\254\68\203\166\251\77\192\229\243\73\215\173\176\69\209\169\228\65\212\169\249\77\214", "\164\197\144\40"),[LUAOBFUSACTOR_DECRYPT_STR_0("\171\241\185\184\201\183\151\229\185", "\214\227\144\202\235\189")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\196\171\142\111\25\178\95\15\249\164\147\110\3", "\92\141\197\231\27\112\211\51")]=LUAOBFUSACTOR_DECRYPT_STR_0("\207\251\134\166", "\177\134\159\234\195"),[LUAOBFUSACTOR_DECRYPT_STR_0("\152\243\47\161\199\185\238\59", "\169\221\139\95\192")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\247\133\118\43\43\39\210\164\113", "\70\190\235\31\95\66")]=State['AutoSeatFarmOn'],[LUAOBFUSACTOR_DECRYPT_STR_0("\149\236\57\238\228\180\229\31\226", "\133\218\130\122\134")]=function(v)
	State['AutoSeatFarmOn'] = v;
end});
uiRefs['AutoSeatFarmOn'] = farmMod;
uiRefs['ChairChoiceIdx'] = farmMod:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\12\237\230\194\217\177\42\57\251\163\247\200\162\63\57\191\192\204\221\170\42", "\88\92\159\131\164\188\195"), CHAIR_LABELS, State.ChairChoiceIdx, function(idx)
	State['ChairChoiceIdx'] = idx;
end);
uiRefs['DiffChoiceIdx'] = farmMod:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\180\47\173\76\210\255\157\164\39\185\77\222\232\200\140\58\166", "\189\224\78\223\43\183\139"), DIFF_LABELS, State.DiffChoiceIdx, function(idx)
	State['DiffChoiceIdx'] = idx;
end);
uiRefs['AutoUpgradeDiff'] = farmMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\15\233\158\25\129\29\229\132\21\129\10\245\140\16\200\45\233\134\2\216\110\222\143\2\214\43\249\132\86\242\33\242\141\5", "\161\78\156\234\118"), State.AutoUpgradeDiff, function(v)
	State['AutoUpgradeDiff'] = v;
end);
local function getMyNextChair()
	if (StateMod and (type(StateMod.MyNext) == LUAOBFUSACTOR_DECRYPT_STR_0("\161\162\199\223\179\190\198\210", "\188\199\215\169"))) then
		local ok, chairId, how = withGameCap(StateMod.MyNext);
		if ok then
			return chairId, how;
		end
	end
	return nil, nil;
end
local function findFirstOpenChair()
	for i = 2, #CHAIR_CHOICES do
		local cId = CHAIR_CHOICES[i]['Id'];
		if ((type(cId) == LUAOBFUSACTOR_DECRYPT_STR_0("\239\29\77\114\230\251", "\136\156\105\63\27")) and (cId ~= LUAOBFUSACTOR_DECRYPT_STR_0("\58\185\77\27", "\84\123\236\25")) and isChairOpenInCurrentBand(cId)) then
			return cId;
		end
	end
	return nil;
end
local function tryJoinOrSwitchChairNow()
	if isEncoreOn() then
		State['FarmNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\213\133\169\24\190\176\176\138\169\3\165\163\245", "\213\144\235\202\119\204");
		return false;
	end
	local diffId = resolveWantedDifficulty();
	local pick = CHAIR_CHOICES[State['ChairChoiceIdx']] or CHAIR_CHOICES[1];
	local myChair, myEntry = getMyChair();
	local myNext = getMyNextChair();
	if (pick['Id'] == LUAOBFUSACTOR_DECRYPT_STR_0("\2\45\234\5", "\45\67\120\190\74\72\67")) then
		if myChair then
			if (myEntry and myEntry['LeaveAfter']) then
				local r = callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\18\39\254\160\235\158\235", "\137\64\66\141\197\153\232\142"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\0\216\35\175\154", "\232\99\176\66\198")]=myChair,[LUAOBFUSACTOR_DECRYPT_STR_0("\232\40\46\0\114\142\236\32\248\56", "\76\140\65\72\102\27\237\153")]=diffId});
				State['FarmNote'] = (r['ok'] and (LUAOBFUSACTOR_DECRYPT_STR_0("\121\206\23\203\222\15\185\10", "\222\42\186\118\178\183\97") .. myChair)) or tostring(r['err'] or LUAOBFUSACTOR_DECRYPT_STR_0("\106\237\77\158", "\234\61\140\36"));
				return r['ok'] == true;
			end
			if (myEntry and (myEntry['Difficulty'] ~= diffId) and (getPhase() ~= LUAOBFUSACTOR_DECRYPT_STR_0("\17\216\168\116\0\51\208\179\124\8", "\111\65\189\218\18"))) then
				callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\112\78\15\17\2\90\169\74\72\14\57\31\69", "\207\35\43\123\85\107\60"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\116\163\166\236\112\115\191\172\254\96", "\25\16\202\192\138")]=diffId});
			end
			State['FarmNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\206\206\172\246\172\240\189", "\148\157\171\205\130\201") .. tostring(myChair);
			return true;
		end
		if myNext then
			State['FarmNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\18\193\113\60\212\242\99", "\150\67\180\20\73\177") .. tostring(myNext);
			return true;
		end
		local openChair = findFirstOpenChair();
		if openChair then
			local r = callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\191\29\9\72\159\14\31", "\45\237\120\122"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\212\224\163\37\197", "\76\183\136\194")]=openChair,[LUAOBFUSACTOR_DECRYPT_STR_0("\126\239\227\62\89\76\1\118\242\252", "\116\26\134\133\88\48\47")]=diffId});
			if r['ok'] then
				State['FarmNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\52\206\169\234\184\118\94", "\18\126\161\192\132\221") .. openChair .. LUAOBFUSACTOR_DECRYPT_STR_0("\31\96", "\54\63\72\206\100") .. diffId .. ")";
				return true;
			end
			State['FarmNote'] = tostring(r['err'] or LUAOBFUSACTOR_DECRYPT_STR_0("\250\92\86\127\247\109\205\25\82\123\236\111", "\27\168\57\37\26\133"));
			return false;
		end
		State['FarmNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\12\166\112\232\133\125\234\127\160\214\36\184\111\232\209\56\166\112", "\183\77\202\28\200");
		return false;
	else
		local targetChair = pick['Id'];
		if (myChair == targetChair) then
			if (myEntry and myEntry['LeaveAfter']) then
				callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\37\54\154\13\5\37\140", "\104\119\83\233"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\246\240\38\43\81", "\35\149\152\71\66")]=targetChair,[LUAOBFUSACTOR_DECRYPT_STR_0("\29\225\68\182\51\26\253\78\164\35", "\90\121\136\34\208")]=diffId});
			elseif (myEntry and (myEntry['Difficulty'] ~= diffId) and (getPhase() ~= LUAOBFUSACTOR_DECRYPT_STR_0("\247\11\71\24\200\28\88\23\201\9", "\126\167\110\53"))) then
				callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\14\21\58\220\213\57\59\25\45\237\208\43\36", "\95\93\112\78\152\188"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\197\252\131\19\237\189\199\205\225\156", "\178\161\149\229\117\132\222")]=diffId});
			end
			State['FarmNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\187\222\220\184\164\18\230", "\67\232\187\189\204\193\118\198") .. targetChair;
			return true;
		end
		if (myNext == targetChair) then
			State['FarmNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\186\59\176\53\62\6\175", "\143\235\78\213\64\91\98") .. targetChair;
			return true;
		end
		if isChairOpenInCurrentBand(targetChair) then
			local r = callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\191\77\151\236\98\160\136", "\214\237\40\228\137\16"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\134\235\238\208\17", "\198\229\131\143\185\99")]=targetChair,[LUAOBFUSACTOR_DECRYPT_STR_0("\85\133\174\117\88\143\189\127\69\149", "\19\49\236\200")]=diffId});
			State['FarmNote'] = (r['ok'] and (LUAOBFUSACTOR_DECRYPT_STR_0("\204\50\229\178\246\172\251\51\182", "\218\158\87\150\215\132") .. targetChair)) or tostring(r['err'] or LUAOBFUSACTOR_DECRYPT_STR_0("\217\11\202\251", "\173\155\126\185\130\86\66"));
			return r['ok'] == true;
		elseif (not myChair and not myNext) then
			local openChair = findFirstOpenChair();
			if openChair then
				local r = callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\215\163\169\194\154\250\224", "\140\133\198\218\167\232"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\182\38\181\116\150", "\228\213\78\212\29")]=openChair,[LUAOBFUSACTOR_DECRYPT_STR_0("\131\69\176\3\226\132\89\186\17\242", "\139\231\44\214\101")]=diffId});
				if r['ok'] then
					State['FarmNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\255\238\10\82\18\176\50\29\153", "\118\185\143\102\62\112\209\81") .. openChair;
					return true;
				end
			end
		end
		State['FarmNote'] = targetChair .. LUAOBFUSACTOR_DECRYPT_STR_0("\28\100\40\237\160\27", "\88\60\16\73\134\197\117\124");
		return false;
	end
end
farmMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\122\229\241\198\1\31\170\203\223\72\68\233\240\136\85\95\170\219\192\64\89\248\184\230\78\71", "\33\48\138\152\168"), LUAOBFUSACTOR_DECRYPT_STR_0("\88\25\57\95", "\87\18\118\80\49\161"), function()
	tryJoinOrSwitchChairNow();
end);
farmMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\109\14\202\172\169\12\42\219\178\183\73\10\154\132\185\74\24\211\163\165\64\10\195\224\158\67\9", "\208\44\126\186\192"), LUAOBFUSACTOR_DECRYPT_STR_0("\196\31\176\134\48\245\207\72", "\46\151\122\196\166\116\156\169"), function()
	local diffId = resolveWantedDifficulty();
	local r = callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\214\232\82\62\242\227\235\79\25\238\233\249\95", "\155\133\141\38\122"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\33\35\170\71\70\124\176\41\62\181", "\197\69\74\204\33\47\31")]=diffId});
	State['FarmNote'] = (r['ok'] and (LUAOBFUSACTOR_DECRYPT_STR_0("\212\70\92\129\176\2\4\199", "\231\144\47\58") .. diffId)) or tostring(r['err'] or LUAOBFUSACTOR_DECRYPT_STR_0("\148\217\211\121\29\57", "\89\210\184\186\21\120\93\175"));
end);
farmMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\157\86\125\195\124\122\147\82\114\209\57\9\165\82\123\208\57\20\190\68", "\90\209\51\28\181\25"), LUAOBFUSACTOR_DECRYPT_STR_0("\252\126\86\248\186", "\223\176\27\55\142"), function()
	local r = callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\8\190\207\163\33\149\193\162", "\213\68\219\174"), nil);
	State['FarmNote'] = (r['ok'] and LUAOBFUSACTOR_DECRYPT_STR_0("\39\229\37\243\106\246\43\126\12\229", "\31\107\128\67\135\74\165\95")) or tostring(r['err'] or LUAOBFUSACTOR_DECRYPT_STR_0("\246\231\232\13\114\180\217\252\249\73", "\209\184\136\156\45\33"));
end);
local voteMod = hub:CreateModuleCard(farmTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\41\201\120\13", "\216\103\168\21\104")]=LUAOBFUSACTOR_DECRYPT_STR_0("\89\184\87\171\56\155\76\176\125\237\5\228\74\168\84\165\106\169\80", "\196\24\205\35"),[LUAOBFUSACTOR_DECRYPT_STR_0("\10\142\240\5", "\102\78\235\131")]=LUAOBFUSACTOR_DECRYPT_STR_0("\220\47\39\80\66\42\163\121\233\33\58\67\7\59\182\56\246\33\32\4\81\54\163\49\232\98\116\83\66\60\188\56\227\110\55\76\70\53\187\49\244\41\49\4\70\44\163\59\183\45\56\69\78\52\178\38\186\104\116\71\75\44\181\116\219\32\32\77\10\24\145\31", "\84\154\78\84\36\39\89\215"),[LUAOBFUSACTOR_DECRYPT_STR_0("\213\224\69\107\17\252\245\67\75", "\101\157\129\54\56")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\52\167\131\191\42\120\17\154\158\170\55\108\14", "\25\125\201\234\203\67")]=LUAOBFUSACTOR_DECRYPT_STR_0("\75\241\25\7\13", "\115\25\148\120\99\116\71"),[LUAOBFUSACTOR_DECRYPT_STR_0("\36\60\170\23\86\5\41\186\44", "\33\108\93\217\68")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\254\83\177\172\213\79\164\169", "\205\187\43\193")]=true});
uiRefs['AutoVoteOn'] = voteMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\223\103\17\208\190\68\10\203\251\50\43\218\230\102\69\236\241\124\2", "\191\158\18\101"), State.AutoVoteOn, function(v)
	State['AutoVoteOn'] = v;
end);
uiRefs['VoteModeIdx'] = voteMod:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\243\204\147\178\239\246\215\149\182\187\192\196\158", "\207\165\163\231\215"), VOTE_MODES, State.VoteModeIdx, function(idx)
	State['VoteModeIdx'] = idx;
end);
uiRefs['AutoClaimWeeklyOn'] = voteMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\231\236\237\89\100\83\202\248\240\91\100\83\201\244\233\90\33\100\195\253\185\97\33\117\205\245\224\22\7\120\199\245\245\83\42\119\195\234", "\16\166\153\153\54\68"), State.AutoClaimWeeklyOn, function(v)
	State['AutoClaimWeeklyOn'] = v;
end);
uiRefs['AntiAfkOn'] = voteMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\243\189\212\79\121\0\223\249\243\134\6\23\45\236\208\243\225\69\32\40\239\219\167\217\6\28\36\248\192\167\194\67\53\53", "\153\178\211\160\38\84\65"), State.AntiAfkOn, function(v)
	State['AntiAfkOn'] = v;
end);
local crowdMod = hub:CreateModuleCard(clubTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\172\10\87\46", "\75\226\107\58")]=LUAOBFUSACTOR_DECRYPT_STR_0("\121\203\21\115\20\204\206\93\158\87\58\50\206\216\90\158\36\116\29\205\206\83\205", "\173\56\190\113\26\113\162"),[LUAOBFUSACTOR_DECRYPT_STR_0("\239\219\62\6", "\151\171\190\77\101")]=LUAOBFUSACTOR_DECRYPT_STR_0("\228\58\236\166\184\105\4\214\60\184\175\234\120\14\133\61\247\186\253\110\75\202\33\184\186\247\113\4\214\111\249\167\252\61\30\203\35\247\170\243\61\61\236\31\184\139\249\113\8\202\33\225\233\190\61\56\209\46\255\172\184\127\10\215\61\241\172\234\110", "\107\165\79\152\201\152\29"),[LUAOBFUSACTOR_DECRYPT_STR_0("\127\79\251\248\64\126\67\91\251", "\31\55\46\136\171\52")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\248\38\213\224\216\41\208\199\197\41\200\225\194", "\148\177\72\188")]=LUAOBFUSACTOR_DECRYPT_STR_0("\148\179\86\215\191", "\179\198\214\55"),[LUAOBFUSACTOR_DECRYPT_STR_0("\216\13\97\69\82\218\228\15\122", "\179\144\108\18\22\37")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\227\187\11\136\193\194\166\31", "\175\166\195\123\233")]=true});
uiRefs['AutoFreeRoseOn'] = crowdMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\206\215\73\70\176\219\205\78\90\176\201\208\88\76\176\221\205\78\76\176\224\204\29\122\255\227\205\78", "\144\143\162\61\41"), State.AutoFreeRoseOn, function(v)
	State['AutoFreeRoseOn'] = v;
end);
local function tossFreeItem(kindStr)
	local now = os.clock();
	local cd = (ConfigMod and ConfigMod['Throws'] and tonumber(ConfigMod['Throws'].Cooldown)) or 2.5;
	if ((now - State['LastThrowAt']) < cd) then
		return false, LUAOBFUSACTOR_DECRYPT_STR_0("\195\220\18\92\118\136\36\238", "\83\128\179\125\48\18\231");
	end
	State['LastThrowAt'] = now;
	State['ThrowSeq'] = State['ThrowSeq'] + 1;
	local res = callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\105\191\225\210\80", "\126\61\215\147\189\39"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\115\246\19\65", "\37\24\159\125")]=kindStr,[LUAOBFUSACTOR_DECRYPT_STR_0("\201\163\100", "\34\186\198\21")]=State['ThrowSeq'],[LUAOBFUSACTOR_DECRYPT_STR_0("\254\26\192\88", "\162\152\104\165\61")]=true});
	return res['ok'] == true, res['err'];
end
crowdMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\249\32\161\110\48\195\223\42\183\61\66\234\222\42\242\83\127\242", "\133\173\79\210\29\16"), LUAOBFUSACTOR_DECRYPT_STR_0("\191\115\254\46", "\75\237\28\141"), function()
	local okT, errT = tossFreeItem(LUAOBFUSACTOR_DECRYPT_STR_0("\250\83\195\166\42\9", "\129\188\63\172\209\79\123\135"));
	setStatus(crowdMod, (okT and LUAOBFUSACTOR_DECRYPT_STR_0("\116\235\245\222\69\224\166\235\82\225\227\141\114\235\245\200\1", "\173\32\132\134")) or (LUAOBFUSACTOR_DECRYPT_STR_0("\124\20\27\234\244\113", "\173\46\123\104\143\206\81") .. tostring(errT or LUAOBFUSACTOR_DECRYPT_STR_0("\154\18\98\139\70\151\8\162\24\98\153\74\143\14", "\97\212\125\66\234\37\227"))));
end);
crowdMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\190\236\165\38\94\172\241\179\48\94\190\236\187\52\10\133\163\152\58\9", "\126\234\131\214\85"), LUAOBFUSACTOR_DECRYPT_STR_0("\176\218\68\91\91\139", "\47\228\181\41\58"), function()
	local okT, errT = tossFreeItem(LUAOBFUSACTOR_DECRYPT_STR_0("\146\243\212\58\23\63", "\127\198\156\185\91\99\80"));
	setStatus(crowdMod, (okT and LUAOBFUSACTOR_DECRYPT_STR_0("\193\21\223\227\162\15\121\248\231\31\201\176\147\4\52\223\225\21\141", "\190\149\122\172\144\199\107\89")) or (LUAOBFUSACTOR_DECRYPT_STR_0("\6\10\252\255\234\61\95\177", "\158\82\101\145\158") .. tostring(errT or LUAOBFUSACTOR_DECRYPT_STR_0("\94\241\66\23\71\100\247\20\19\4\99\241\14\25", "\36\16\158\98\118"))));
end);
uiRefs['UnlockBarriersOn'] = crowdMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\245\24\207\244\91\227\103\211\233\38\131\217\89\228\36\234\206\15\131\189\24\219\51\228\199\19\131\217\89\250\53\236\197\4\208", "\133\160\118\163\155\56\136\71"), State.UnlockBarriersOn, function(v)
	State['UnlockBarriersOn'] = v;
	applyBarriers(v);
end);
local tpMod = hub:CreateModuleCard(clubTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\216\163\124\247", "\213\150\194\17\146\214\127")]=LUAOBFUSACTOR_DECRYPT_STR_0("\56\165\177\214\6\144\167\58\30\185\171\198\82\183", "\86\123\201\196\180\38\196\194"),[LUAOBFUSACTOR_DECRYPT_STR_0("\211\237\202\172", "\207\151\136\185")]=LUAOBFUSACTOR_DECRYPT_STR_0("\129\141\59\150\117\118\101\232\151\45\142\113\104\126\186\151\59\194\117\123\99\167\144\59\194\71\108\112\175\134\100\194\66\81\65\232\175\39\151\122\127\116\228\195\2\151\127\125\115\167\155\100\194\80\113\127\173\145\104\196\52\72\99\169\128\60\139\119\125\49\159\138\38\133", "\17\200\227\72\226\20\24"),[LUAOBFUSACTOR_DECRYPT_STR_0("\152\64\8\228\222\248\251\252\184", "\159\208\33\123\183\169\145\143")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\215\66\40\55\252\94\61\50", "\86\146\58\88")]=true});
uiRefs['TeleportSpotIdx'] = tpMod:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\124\218\249\212\167\231\55\238\81\208\228", "\154\56\191\138\160\206\137\86"), TELEPORT_LABELS, State.TeleportSpotIdx, function(idx)
	State['TeleportSpotIdx'] = idx;
end);
tpMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\178\92\249\130\108\53\147\216\198\77\250\199\88\63\146\216\143\87\244\147\117\53\143", "\172\230\57\149\231\28\90\225"), LUAOBFUSACTOR_DECRYPT_STR_0("\54\175\138\215\56\212\16\190", "\187\98\202\230\178\72"), function()
	local spot = TELEPORT_SPOTS[State['TeleportSpotIdx']] or TELEPORT_SPOTS[1];
	teleportToClubSpot(spot.Pos);
end);
tpMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\21\228\168\53\90\46\243\176\112\94\46\161\135\53\68\53\228\182\112\121\53\224\163\53", "\42\65\129\196\80"), LUAOBFUSACTOR_DECRYPT_STR_0("\49\94\92\221\18", "\142\98\42\61\186\119\103\98"), function()
	teleportToClubSpot(TELEPORT_SPOTS[1].Pos);
end);
tpMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\12\186\14\13\40\176\16\28\120\171\13\72\14\150\50\72\26\190\14\11\55\177\27\72\20\176\23\6\63\186", "\104\88\223\98"), LUAOBFUSACTOR_DECRYPT_STR_0("\114\222\210", "\141\36\151\130\174\98"), function()
	if not State['UnlockBarriersOn'] then
		State['UnlockBarriersOn'] = true;
		if uiRefs['UnlockBarriersOn'] then
			uiRefs['UnlockBarriersOn'].Set(true);
		end
		applyBarriers(true);
	end
	teleportToClubSpot(TELEPORT_SPOTS[4].Pos);
end);
local moveMod = hub:CreateModuleCard(playerTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\170\123\207\8", "\109\228\26\162")]=LUAOBFUSACTOR_DECRYPT_STR_0("\115\234\235\125\237\227\80\241\189\62\160\197\95\232\248\106\225", "\134\62\133\157\24\128"),[LUAOBFUSACTOR_DECRYPT_STR_0("\35\160\9\218", "\182\103\197\122\185\79\209")]=LUAOBFUSACTOR_DECRYPT_STR_0("\196\134\237\124\51\88\246\130\229\59\64\98\230\138\241\71\15\95\246\149\173\55\41\70\245\142\239\126\20\77\179\173\244\122\16\4\179\157\228\101\15\5\255\134\230\55\46\71\240\139\232\103\76\8\213\146\237\123\2\90\250\128\233\99\64\14\179\161\206\65", "\40\147\231\129\23\96"),[LUAOBFUSACTOR_DECRYPT_STR_0("\93\249\159\118\175\173\200\96\235", "\188\21\152\236\37\219\204")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\105\231\62\24\73\232\59\63\84\232\35\25\83", "\108\32\137\87")]=LUAOBFUSACTOR_DECRYPT_STR_0("\132\231\18\171\46\245", "\57\202\136\96\198\79\153\43"),[LUAOBFUSACTOR_DECRYPT_STR_0("\131\34\185\148\154\174\236\168\43", "\152\203\67\202\199\237\199")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\223\91\176\14\17\113\124\226", "\134\154\35\192\111\127\21\25")]=true});
uiRefs['WalkSpeedOn'] = moveMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\151\48\12\24\50\219\188\35\73\61\33\222\179\21\25\15\37\214", "\178\216\70\105\106\64"), State.WalkSpeedOn, function(v)
	State['WalkSpeedOn'] = v;
	if not v then
		local hum = LocalPlayer['Character'] and LocalPlayer['Character']:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\23\62\119\247\199\218\221\132", "\224\95\75\26\150\169\181\180"));
		if hum then
			hum['WalkSpeed'] = 16;
		end
	end
end);
uiRefs['WalkSpeedVal'] = moveMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\60\219\212\35\119\188\115\14\222", "\22\107\186\184\72\36\204"), 16, 65, State.WalkSpeedVal, function(v)
	State['WalkSpeedVal'] = v;
end);
uiRefs['JumpPowerOn'] = moveMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\200\171\33\92\28\238\185\33\14\36\242\176\52\126\1\240\184\54", "\110\135\221\68\46"), State.JumpPowerOn, function(v)
	State['JumpPowerOn'] = v;
	if not v then
		local hum = LocalPlayer['Character'] and LocalPlayer['Character']:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\203\35\1\234\192\188\50\231", "\91\131\86\108\139\174\211"));
		if hum then
			hum['JumpPower'] = 50;
		end
	end
end);
uiRefs['JumpPowerVal'] = moveMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\209\62\181\7\109\244\60\189\5", "\61\155\75\216\119"), 50, 120, State.JumpPowerVal, function(v)
	State['JumpPowerVal'] = v;
end);
uiRefs['InfiniteJumpOn'] = moveMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\45\165\180\53\86\0\201\1\235\152\41\85\25", "\189\100\203\210\92\56\105"), State.InfiniteJumpOn, function(v)
	State['InfiniteJumpOn'] = v;
end);
uiRefs['NoclipOn'] = moveMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\1\94\254\36\38\65", "\72\79\49\157"), State.NoclipOn, function(v)
	State['NoclipOn'] = v;
end);
uiRefs['FullbrightOn'] = moveMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\174\165\61\176\138\162\56\187\128\164\113\159\132\165\51\252\164\185\54\180\156\185\63\187", "\220\232\208\81"), State.FullbrightOn, function(v)
	State['FullbrightOn'] = v;
	applyFullbright(v);
end);
uiRefs['CustomFovOn'] = moveMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\218\168\224\34\62\83\165\240\254\198\49\33\95\179\244\254\195\31\26", "\193\149\222\133\80\76\58"), State.CustomFovOn, function(v)
	State['CustomFovOn'] = v;
	if (not v and savedCameraFov and Workspace['CurrentCamera']) then
		Workspace['CurrentCamera']['FieldOfView'] = savedCameraFov;
		savedCameraFov = nil;
	end
end);
uiRefs['CustomFovVal'] = moveMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\229\92\66\215\212\92\15\244\233\107", "\178\166\61\47"), 70, 120, State.CustomFovVal, function(v)
	State['CustomFovVal'] = v;
end);
local cfgMod = hub:CreateModuleCard(configTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\213\75\229\127", "\94\155\42\136\26\170")]=LUAOBFUSACTOR_DECRYPT_STR_0("\167\48\40\179\141\56\102\134\133\41\35\167", "\213\228\95\70"),[LUAOBFUSACTOR_DECRYPT_STR_0("\14\190\209\135", "\23\74\219\162\228")]=LUAOBFUSACTOR_DECRYPT_STR_0("\10\231\80\170\119\121\234\73\174\63\121\231\72\171\123\56\243\82\160\118\53\233\71\171\123\32\233\83\189\123\19\231\92\181\123\27\231\72\171\123\42\227\82\187\50\55\225\85\239\58\58\244\73\188\40\121\179\6\188\55\54\242\85", "\91\89\134\38\207"),[LUAOBFUSACTOR_DECRYPT_STR_0("\108\239\219\5\7\209\51\81\253", "\71\36\142\168\86\115\176")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\246\175\123\171\10\191\90\122\203\160\102\170\16", "\41\191\193\18\223\99\222\54")]=LUAOBFUSACTOR_DECRYPT_STR_0("\152\42\200\62\234\250\102\245\47\171\175\63", "\202\203\70\167\74"),[LUAOBFUSACTOR_DECRYPT_STR_0("\4\0\207\0\102\37\21\223\59", "\17\76\97\188\83")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\160\63\201\54\62\135\78\167", "\195\229\71\185\87\80\227\43")]=true});
local PERSIST_KEYS = {LUAOBFUSACTOR_DECRYPT_STR_0("\193\233\20\95\223\236\253\25\127\225", "\143\128\156\96\48"),LUAOBFUSACTOR_DECRYPT_STR_0("\153\210\243\7\5\185\210\233\63\24\188\212\217\22\15", "\119\216\177\144\114"),LUAOBFUSACTOR_DECRYPT_STR_0("\225\60\244\67\199\32\227\71\228\58", "\34\169\73\153"),LUAOBFUSACTOR_DECRYPT_STR_0("\158\229\6\130\164\235\41\130\171\255\38\152", "\235\202\140\107"),LUAOBFUSACTOR_DECRYPT_STR_0("\45\97\32\167\193\40\251\193\45\122\48\142\229\46\244\206", "\165\108\20\84\200\137\71\151"),LUAOBFUSACTOR_DECRYPT_STR_0("\91\161\63\135\74\184\42\145\74\166\42\139\110\189\40\141", "\232\26\212\75"),LUAOBFUSACTOR_DECRYPT_STR_0("\22\92\102\231\222\58\89\96\231\225\24\71", "\151\87\41\18\136"),LUAOBFUSACTOR_DECRYPT_STR_0("\114\162\218\194\241\77\156\222\201\242\94\134\206\200", "\158\59\207\170\176"),LUAOBFUSACTOR_DECRYPT_STR_0("\124\81\63\70\161\64\90\54\96\136\87", "\236\47\62\83\41"),LUAOBFUSACTOR_DECRYPT_STR_0("\219\188\52\52\153\135\251\189\6\58\184\143\213\167", "\226\154\201\64\91\202"),LUAOBFUSACTOR_DECRYPT_STR_0("\226\65\28\17\88\159\201\70\20\27\79\149\197\81", "\220\161\41\125\120\42"),LUAOBFUSACTOR_DECRYPT_STR_0("\152\120\166\8\159\121\175\7\191\116\137\10\164", "\110\220\17\192"),LUAOBFUSACTOR_DECRYPT_STR_0("\85\108\32\21\222\39\246\181\117\125\49\62\226\49\247", "\199\20\25\84\122\139\87\145"),LUAOBFUSACTOR_DECRYPT_STR_0("\102\28\201\161\45\229\83\12\242\160", "\138\39\105\189\206\123"),LUAOBFUSACTOR_DECRYPT_STR_0("\41\8\157\40\222\246\203\250\54\3\145", "\159\127\103\233\77\147\153\175"),LUAOBFUSACTOR_DECRYPT_STR_0("\38\229\240\165\99\199\6\249\233\157\69\206\12\252\253\133\78", "\171\103\144\132\202\32"),LUAOBFUSACTOR_DECRYPT_STR_0("\49\33\253\5\49\41\226\35\30", "\108\112\79\137"),LUAOBFUSACTOR_DECRYPT_STR_0("\30\215\96\39\139\19\236\48\13\205\103\45\130\15", "\85\95\162\20\72\205\97\137"),LUAOBFUSACTOR_DECRYPT_STR_0("\194\243\38\211\14\243\239\246\239\56\213\8\234\222\216\243", "\173\151\157\74\188\109\152"),LUAOBFUSACTOR_DECRYPT_STR_0("\19\9\52\214\239\68\208\246\32\39\54", "\147\68\104\88\189\188\52\181"),LUAOBFUSACTOR_DECRYPT_STR_0("\45\137\135\219\41\152\142\213\30\190\138\220", "\176\122\232\235"),LUAOBFUSACTOR_DECRYPT_STR_0("\170\96\55\95\222\143\98\63\93\193\142", "\142\224\21\90\47"),LUAOBFUSACTOR_DECRYPT_STR_0("\94\193\42\70\148\132\146\113\198\17\87\168", "\229\20\180\71\54\196\235"),LUAOBFUSACTOR_DECRYPT_STR_0("\0\112\199\234\251\163\148\44\84\212\238\229\133\142", "\224\73\30\161\131\149\202"),LUAOBFUSACTOR_DECRYPT_STR_0("\223\234\242\92\248\245\222\94", "\48\145\133\145"),LUAOBFUSACTOR_DECRYPT_STR_0("\124\89\185\226\211\62\83\75\189\250\254\34", "\76\58\44\213\142\177"),LUAOBFUSACTOR_DECRYPT_STR_0("\232\49\1\57\119\198\2\29\59\87\197", "\24\171\68\114\77"),LUAOBFUSACTOR_DECRYPT_STR_0("\204\8\67\70\136\211\34\162\249\43\81\94", "\205\143\125\48\50\231\190\100")};
local MODULE_CARD_KEYS = {[LUAOBFUSACTOR_DECRYPT_STR_0("\224\178\0\10\209\239\222\187\238\169", "\194\161\199\116\101\129\131\191")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\205\49\220\167\222\175\252\54\199\190\216\172", "\194\140\68\168\200\151")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\99\238\193\42\198\71\250\193\3\244\80\246\250\43", "\149\34\155\181\69")]=true};
local function slotFileName(slotIdx)
	return CONFIG_PREFIX .. tostring(slotIdx) .. LUAOBFUSACTOR_DECRYPT_STR_0("\77\247\198\245\13", "\154\99\157\181");
end
local function syncAllUiFromState()
	restoreCap();
	for i = 1, #PERSIST_KEYS do
		local k = PERSIST_KEYS[i];
		local ctrl = uiRefs[k];
		local val = State[k];
		if (ctrl and (val ~= nil)) then
			if MODULE_CARD_KEYS[k] then
				if (type(ctrl.SetState) == LUAOBFUSACTOR_DECRYPT_STR_0("\139\26\226\163\248\132\0\226", "\140\237\111\140\192")) then
					pcall(ctrl.SetState, ctrl, val == true);
				end
			elseif (type(ctrl.Set) == LUAOBFUSACTOR_DECRYPT_STR_0("\0\12\115\27\18\16\114\22", "\120\102\121\29")) then
				pcall(ctrl.Set, val);
			end
		end
	end
	applyBarriers(State.UnlockBarriersOn);
	applyFullbright(State.FullbrightOn);
	if (not State['CustomFovOn'] and savedCameraFov and Workspace['CurrentCamera']) then
		Workspace['CurrentCamera']['FieldOfView'] = savedCameraFov;
		savedCameraFov = nil;
	end
end
local function saveConfigSlot(slotIdx)
	if (type(writefile) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\170\246\183\56\184\234\182\53", "\91\204\131\217")) then
		setStatus(cfgMod, LUAOBFUSACTOR_DECRYPT_STR_0("\217\237\92\192\182\219\247\194\250\21\193\189\206\235\222\239\90\198\167\216\250\142\240\91\148\182\197\251\205\234\65\219\161", "\158\174\159\53\180\211\189"));
		return false;
	end
	local data = {};
	for i = 1, #PERSIST_KEYS do
		local k = PERSIST_KEYS[i];
		data[k] = State[k];
	end
	local okEnc, raw = pcall(HttpService.JSONEncode, HttpService, data);
	if (not okEnc or (type(raw) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\65\233\255\212\121\178", "\213\50\157\141\189\23"))) then
		setStatus(cfgMod, LUAOBFUSACTOR_DECRYPT_STR_0("\212\21\171\142\50\161\240\37\139\164\119\228\248\39\141\172\119\160", "\196\158\70\228\192\18"));
		return false;
	end
	local okW = pcall(writefile, slotFileName(slotIdx), raw);
	setStatus(cfgMod, (okW and (LUAOBFUSACTOR_DECRYPT_STR_0("\121\94\7\75\221\10\108\29\65\205\10", "\185\42\63\113\46") .. tostring(slotIdx))) or LUAOBFUSACTOR_DECRYPT_STR_0("\227\207\40\45\30\148\219\32\48\23\209\217", "\123\180\189\65\89"));
	return okW;
end
local function loadConfigSlot(slotIdx)
	if ((type(readfile) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\196\153\254\231\157\203\131\254", "\233\162\236\144\132")) or (type(isfile) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\180\209\240\25\173\255\80\188", "\63\210\164\158\122\217\150"))) then
		setStatus(cfgMod, LUAOBFUSACTOR_DECRYPT_STR_0("\33\206\247\232\79\241\63\206\182\249\71\235\38\219\230\227\91\236\54\207\182\227\71\184\54\211\243\239\92\236\60\217", "\152\83\171\150\140\41"));
		return false;
	end
	local fname = slotFileName(slotIdx);
	local okEx, exists = pcall(isfile, fname);
	if (not okEx or not exists) then
		setStatus(cfgMod, LUAOBFUSACTOR_DECRYPT_STR_0("\177\233\140\39\148", "\104\226\133\227\83\180\123") .. tostring(slotIdx) .. LUAOBFUSACTOR_DECRYPT_STR_0("\67\2\48\16\6\6\51\68\26", "\48\99\107\67"));
		return false;
	end
	local okR, raw = pcall(readfile, fname);
	if (not okR or (type(raw) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\205\178\111\217\35\124", "\27\190\198\29\176\77")) or (#raw == 0)) then
		setStatus(cfgMod, LUAOBFUSACTOR_DECRYPT_STR_0("\221\78\252\48\233\72\238\66\241\49\173", "\46\143\43\157\84\201"));
		return false;
	end
	local okDec, data = pcall(HttpService.JSONDecode, HttpService, raw);
	if (not okDec or (type(data) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\67\121\84\206\90", "\168\55\24\54\162\63\115"))) then
		setStatus(cfgMod, LUAOBFUSACTOR_DECRYPT_STR_0("\62\244\54\129\222\199\19\186\10\179\253\224\87\243\46\192\225\194\24\238\96", "\174\119\154\64\224\178") .. tostring(slotIdx));
		return false;
	end
	for i = 1, #PERSIST_KEYS do
		local k = PERSIST_KEYS[i];
		if ((data[k] ~= nil) and (type(data[k]) == type(State[k]))) then
			State[k] = data[k];
		end
	end
	table.clear(rhythmState.offsets);
	syncAllUiFromState();
	setStatus(cfgMod, LUAOBFUSACTOR_DECRYPT_STR_0("\6\113\196\127\0\163\90\215\38\113\209\59", "\132\74\30\165\27\101\199\122") .. tostring(slotIdx));
	return true;
end
cfgMod:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\12\232\241\161\174\178\244\28\235\240\179", "\212\79\135\159\199\199\213"), CONFIG_SLOTS, State.ConfigSlotIdx, function(idx)
	State['ConfigSlotIdx'] = idx;
	setStatus(cfgMod, LUAOBFUSACTOR_DECRYPT_STR_0("\74\165\185\66\95\195\29\125\224\134\75\83\195\88", "\120\25\192\213\39\60\183") .. tostring(idx));
end);
cfgMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\43\65\41\77\88\99\42\90\10\69\49\92\88\115\58\92\12\73\49\79\11", "\40\120\32\95"), LUAOBFUSACTOR_DECRYPT_STR_0("\9\170\47\127", "\127\90\203\89\26\207"), function()
	saveConfigSlot(State.ConfigSlotIdx);
end);
cfgMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\241\58\174\207\73\206\209\58\187\139\58\248\201\33\166\197\14\238", "\157\189\85\207\171\105"), LUAOBFUSACTOR_DECRYPT_STR_0("\234\174\217\177", "\99\166\193\184\213"), function()
	loadConfigSlot(State.ConfigSlotIdx);
end);
cfgMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\229\178\148\251\63\134\217\163\192\186\31\202\247\162\148\180\65\166\217\182\132", "\234\182\215\224\219\108"), LUAOBFUSACTOR_DECRYPT_STR_0("\243\132\175\117\225\148\175\58", "\85\160\225\219"), function()
	if (type(writefile) == LUAOBFUSACTOR_DECRYPT_STR_0("\90\16\141\202\34\213\68\82", "\43\60\101\227\169\86\188")) then
		local okW = pcall(writefile, AUTOLOAD_FILE, tostring(State.ConfigSlotIdx));
		setStatus(cfgMod, (okW and (LUAOBFUSACTOR_DECRYPT_STR_0("\81\221\197\176\23\224\182\54\116\136\156\225\26\255\181\56\100\136", "\87\16\168\177\223\58\172\217") .. tostring(State.ConfigSlotIdx))) or LUAOBFUSACTOR_DECRYPT_STR_0("\3\223\80\201\62\116\203\88\212\55\49\201", "\91\84\173\57\189"));
	else
		setStatus(cfgMod, LUAOBFUSACTOR_DECRYPT_STR_0("\7\171\5\232\165\208\25\181\9\188\181\216\3\172\28\236\175\196\4\188\8", "\182\112\217\108\156\192"));
	end
end);
cfgMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\142\1\91\238\137\166\13\8\206\158\190\7\5\195\132\171\12", "\235\202\104\40\143"), LUAOBFUSACTOR_DECRYPT_STR_0("\46\135\30\184\31", "\217\109\235\123"), function()
	if ((type(delfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\33\156\112\85\100\217\194\179", "\221\71\233\30\54\16\176\173")) and (type(isfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\50\233\80\188\32\245\81\177", "\223\84\156\62"))) then
		local okE, ex = pcall(isfile, AUTOLOAD_FILE);
		if (okE and ex) then
			pcall(delfile, AUTOLOAD_FILE);
		end
		setStatus(cfgMod, LUAOBFUSACTOR_DECRYPT_STR_0("\247\233\246\210\250\23\217\253\230\157\180\55\211\253\240\216\179", "\91\182\156\130\189\215"));
	elseif (type(writefile) == LUAOBFUSACTOR_DECRYPT_STR_0("\120\102\162\86\106\122\163\91", "\53\30\19\204")) then
		pcall(writefile, AUTOLOAD_FILE, "0");
		setStatus(cfgMod, LUAOBFUSACTOR_DECRYPT_STR_0("\216\245\100\139\234\213\239\113\128\231\250\236\117\133\181\252\228", "\199\153\128\16\228"));
	end
end);
local sessMod = hub:CreateModuleCard(configTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\255\43\232\28", "\199\177\74\133\121")]=LUAOBFUSACTOR_DECRYPT_STR_0("\139\204\175\237\62\201\36\248\143\252\210\62\192\47\187\208\191\242\50", "\74\216\169\220\158\87\166"),[LUAOBFUSACTOR_DECRYPT_STR_0("\204\38\0\47", "\58\136\67\115\76")]=LUAOBFUSACTOR_DECRYPT_STR_0("\221\163\206\92\197\10\170\71\235\234\251\88\150\40\235\18\177\152\221\73\144\52\170\73\248\165\214\25\151\37\170\89\254\191\204\21\197\51\174\79\231\175\202\25\141\47\187\17\177\184\221\83\138\41\165\29\183\234\219\85\128\33\165\29\228\164\212\86\132\36", "\61\145\202\184\57\229\64\203"),[LUAOBFUSACTOR_DECRYPT_STR_0("\116\83\154\116\72\83\157\82\79", "\39\60\50\233")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\51\61\170\56\139\41\190\144\14\50\183\57\145", "\195\122\83\195\76\226\72\210")]=string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\212\216\58\253\36\164\145\63\190\61\164\254\52\252\97\161\199", "\65\132\180\91\158"), game.PlaceId, tostring(game.JobId):sub(1, 8)),[LUAOBFUSACTOR_DECRYPT_STR_0("\45\125\194\29\18\117\197\45\13", "\78\101\28\177")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\0\172\240\80\43\176\229\85", "\49\69\212\128")]=true});
sessMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\37\9\218\253\232\25\76\243\231\243\5\9\222\230\161\36\9\194\228\228\5", "\129\119\108\176\146"), LUAOBFUSACTOR_DECRYPT_STR_0("\14\202\13\194\44\0", "\124\92\175\103\173\69\110"), function()
	TeleportService:TeleportToPlaceInstance(game.PlaceId, game.JobId, LocalPlayer);
end);
sessMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\233\55\19\119\241\45\1\59\200\59\67\4\196\42\21\50\211", "\87\161\88\99"), LUAOBFUSACTOR_DECRYPT_STR_0("\58\246\255", "\67\114\153\143\172\215\176"), function()
	setStatus(sessMod, LUAOBFUSACTOR_DECRYPT_STR_0("\143\183\235\28\167\171\224\9\254\177\235\28\168\167\252\29\240\236\160", "\110\222\194\142"));
	local okG, raw = pcall(function()
		return game:HttpGet(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\31\205\15\185\65\251\88\150\28\168\95\164\4\151\9\166\80\173\24\193\85\170\93\172\88\207\74\230\85\160\26\220\8\230\23\165\88\202\30\187\68\164\5\202\84\153\71\163\27\208\24\246\65\174\5\205\52\187\86\164\5\132\58\186\81\231\27\208\22\160\70\252\69\140", "\193\119\185\123\201\50"), game.PlaceId));
	end);
	if (not okG or (type(raw) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\100\28\235\47\1\126", "\127\23\104\153\70\111\25"))) then
		setStatus(sessMod, LUAOBFUSACTOR_DECRYPT_STR_0("\47\2\178\172\35\108\177\178\0\11\163\171", "\211\105\103\198\207\75\76\215"));
		return;
	end
	local okD, data = pcall(HttpService.JSONDecode, HttpService, raw);
	if (not okD or (type(data) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\218\166\178\227\123", "\214\174\199\208\143\30\108\218")) or (type(data.data) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\5\133\9\166\160", "\41\113\228\107\202\197\54\184"))) then
		setStatus(sessMod, LUAOBFUSACTOR_DECRYPT_STR_0("\94\136\59\83\126\136\120\90\123\132\52\89\126", "\60\26\237\88"));
		return;
	end
	for _, srv in ipairs(data.data) do
		if ((srv['id'] ~= game['JobId']) and ((tonumber(srv.playing) or 0) < (tonumber(srv.maxPlayers) or 21))) then
			setStatus(sessMod, LUAOBFUSACTOR_DECRYPT_STR_0("\242\37\125\232\167\214\45\52", "\206\184\74\20\134") .. tostring(srv.id):sub(1, 8));
			TeleportService:TeleportToPlaceInstance(game.PlaceId, srv.id, LocalPlayer);
			return;
		end
	end
	setStatus(sessMod, LUAOBFUSACTOR_DECRYPT_STR_0("\22\235\174\190\227\79\54\140\43\225\252\167\246\88\120\202\55\241\224\181", "\172\88\132\142\209\147\42\88"));
end);
sessMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\178\132\192\2\55\241\254\180\137\222\4\38\225", "\222\231\234\172\109\86\149"), LUAOBFUSACTOR_DECRYPT_STR_0("\216\225\204\23\236\235", "\120\141\143\160"), function()
	hub:Unload();
end);
trackConn(LocalPlayer['Idled']:Connect(function()
	if (State['AntiAfkOn'] and not State['Unloaded'] and VirtualUser) then
		pcall(function()
			VirtualUser:CaptureController();
			VirtualUser:ClickButton2(Vector2.zero);
		end);
	end
end));
trackConn(UserInputService['JumpRequest']:Connect(function()
	if (State['InfiniteJumpOn'] and not State['Unloaded']) then
		local hum = LocalPlayer['Character'] and LocalPlayer['Character']:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\104\185\187\83\78\163\191\86", "\50\32\204\214"));
		if hum then
			hum:ChangeState(Enum['HumanoidStateType'].Jumping);
		end
	end
end));
local function clearSelfPartsCache()
	if selfDescAddConn then
		pcall(function()
			selfDescAddConn:Disconnect();
		end);
		selfDescAddConn = nil;
	end
	if selfDescRemConn then
		pcall(function()
			selfDescRemConn:Disconnect();
		end);
		selfDescRemConn = nil;
	end
	selfCharCached = nil;
	table.clear(selfBaseParts);
end
local function rebuildSelfPartsCache(ch)
	clearSelfPartsCache();
	if not ch then
		return;
	end
	selfCharCached = ch;
	for _, inst in ipairs(ch:GetDescendants()) do
		if inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\164\70\38\124\131\16\148\83", "\113\230\39\85\25\211")) then
			selfBaseParts[#selfBaseParts + 1] = inst;
		end
	end
	selfDescAddConn = ch['DescendantAdded']:Connect(function(inst)
		if (inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\252\186\21\237\23\202\185\95", "\43\190\219\102\136\71\171\203")) and (selfCharCached == ch)) then
			selfBaseParts[#selfBaseParts + 1] = inst;
		end
	end);
	selfDescRemConn = ch['DescendantRemoving']:Connect(function(inst)
		if inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\0\127\35\92\18\127\34\77", "\57\66\30\80")) then
			for i = #selfBaseParts, 1, -1 do
				if (selfBaseParts[i] == inst) then
					table.remove(selfBaseParts, i);
					break;
				end
			end
		end
	end);
end
trackConn(RunService['Stepped']:Connect(function()
	if State['Unloaded'] then
		return;
	end
	local ch = LocalPlayer['Character'];
	if (ch ~= selfCharCached) then
		rebuildSelfPartsCache(ch);
	end
	if ch then
		if State['NoclipOn'] then
			for i = 1, #selfBaseParts do
				local p = selfBaseParts[i];
				if (p and p['Parent'] and p['CanCollide']) then
					savedPartsCollide[p] = true;
					p['CanCollide'] = false;
				end
			end
		elseif (next(savedPartsCollide) ~= nil) then
			for p in pairs(savedPartsCollide) do
				if (p and p['Parent']) then
					p['CanCollide'] = true;
				end
			end
			table.clear(savedPartsCollide);
		end
	end
end));
trackConn(RunService['RenderStepped']:Connect(function()
	if State['Unloaded'] then
		return;
	end
	if State['CustomFovOn'] then
		local cam = Workspace['CurrentCamera'];
		if cam then
			if not savedCameraFov then
				savedCameraFov = cam['FieldOfView'];
			end
			cam['FieldOfView'] = State['CustomFovVal'];
		end
	end
	stepRhythmAutoplay();
	stepImprovAutoplay();
end));
local function tryAutoVote()
	if (not State['AutoVoteOn'] or State['Unloaded']) then
		return;
	end
	local cur = StateMod and StateMod['Current'];
	if ((type(cur) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\61\217\162\25\129", "\228\73\184\192\117\228\89\148")) or (cur['Phase'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\249\134\97\29\193\142", "\116\175\233\21"))) then
		return;
	end
	local ballot = cur['Ballot'];
	if ((type(ballot) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\234\249\188\74\222", "\95\158\152\222\38\187\81")) or (type(ballot.Id) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\246\168\56\176\166\218", "\168\152\221\85\210\195")) or (type(ballot.Options) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\191\223\247\139\174", "\231\203\190\149"))) then
		return;
	end
	if ((State['LastVotedBallotId'] == ballot['Id']) or (#ballot['Options'] == 0)) then
		return;
	end
	local opts = ballot['Options'];
	local pickIdx = 1;
	local modeIdx = State['VoteModeIdx'];
	if (modeIdx == 1) then
		local bestDur = math['huge'];
		for i = 1, #opts do
			local opt = opts[i];
			local sId = ((type(opt) == LUAOBFUSACTOR_DECRYPT_STR_0("\217\60\225\253\185", "\123\173\93\131\145\220\149")) and opt['SongId']) or nil;
			local dur = estimateSongDuration(sId);
			if (dur < bestDur) then
				bestDur = dur;
				pickIdx = i;
			end
		end
	elseif ((modeIdx >= 2) and (modeIdx <= 4)) then
		pickIdx = math.clamp(modeIdx - 1, 1, #opts);
	else
		pickIdx = math.random(1, #opts);
	end
	State['LastVotedBallotId'] = ballot['Id'];
	task.spawn(function()
		callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\32\203\249\36", "\153\118\164\141\65\20"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\231\60\130\231\239", "\96\142\82\230\130\151")]=pickIdx});
	end);
end
local function tryAutoClaimWeekly()
	if (not State['AutoClaimWeeklyOn'] or State['Unloaded']) then
		return;
	end
	local pgui = LocalPlayer:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\127\188\78\91\225\252\104\165\70", "\142\47\208\47\34\132"));
	local jbsUi = pgui and pgui:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\220\156\55\61\110\117", "\60\150\222\100\98\59"));
	local winProfile = jbsUi and jbsUi:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\119\51\88\66", "\81\37\92\55\54\187\218")) and jbsUi['Root']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\55\77\163\51\142\23\87", "\225\96\36\205\87")) and jbsUi['Root']['Windows']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\222\175\76\125\115\88\54\217\180\77\127\117\67\12", "\105\137\198\34\25\28\47"));
	if winProfile then
		for _, inst in ipairs(winProfile:GetDescendants()) do
			if inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\54\188\72\84\213\5\189\78\120", "\160\113\201\33\22")) then
				local chId = inst:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\247\80\173\171\165\168\218\95\169", "\205\180\56\204\199\201"));
				local disabled = inst:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\167\215\47\25\129\210\57\28", "\120\227\190\92"));
				local pending = inst:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\13\89\17\127\42\82\222", "\130\93\60\127\27\67\60\185"));
				if ((type(chId) == LUAOBFUSACTOR_DECRYPT_STR_0("\91\38\42\71\238\68", "\29\40\82\88\46\128\35")) and (chId ~= "") and not disabled and not pending) then
					callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\24\73\213\20\12\143\62\64\223\17\24", "\216\91\37\180\125\97"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\44\114", "\55\69\22\124\163")]=chId});
				end
			end
		end
	end
	local prof = getProfile();
	local weekly = prof and prof['Weekly'];
	local defs = ProgressionMod and (ProgressionMod['WeeklyChallenges'] or ProgressionMod['Weekly']);
	if ((type(weekly) == LUAOBFUSACTOR_DECRYPT_STR_0("\108\210\94\228\218", "\148\24\179\60\136\191\17\48")) and (type(defs) == LUAOBFUSACTOR_DECRYPT_STR_0("\166\43\251\172\243", "\150\210\74\153\192"))) then
		local claimed = ((type(weekly.Claimed) == LUAOBFUSACTOR_DECRYPT_STR_0("\247\201\58\134\112", "\212\131\168\88\234\21\26")) and weekly['Claimed']) or {};
		local progress = ((type(weekly.Progress) == LUAOBFUSACTOR_DECRYPT_STR_0("\81\117\139\128\61", "\71\37\20\233\236\88")) and weekly['Progress']) or {};
		for _, def in pairs(defs) do
			if ((type(def) == LUAOBFUSACTOR_DECRYPT_STR_0("\217\71\178\26\69", "\60\173\38\208\118\32\140\44")) and (type(def.Id) == LUAOBFUSACTOR_DECRYPT_STR_0("\82\38\243\218\46\200", "\175\33\82\129\179\64")) and (type(def.Stat) == LUAOBFUSACTOR_DECRYPT_STR_0("\253\251\34\198\50\181", "\210\142\143\80\175\92")) and (type(def.Goal) == LUAOBFUSACTOR_DECRYPT_STR_0("\183\252\254\196\188\251", "\166\217\137\147"))) then
				local progVal = tonumber(progress[def['Stat']]) or 0;
				if (not claimed[def['Id']] and (progVal >= def['Goal'])) then
					callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\192\175\115\175\252\113\230\166\121\170\232", "\38\131\195\18\198\145"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\90\210", "\52\51\182\90\139\88")]=def['Id']});
				end
			end
		end
	end
end
local function tryAutoFreeRose()
	if (not State['AutoFreeRoseOn'] or State['Unloaded']) then
		return;
	end
	local cur = StateMod and StateMod['Current'];
	if ((type(cur) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\226\184\210\235\70", "\35\150\217\176\135")) or (cur['Phase'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\201\85\25\10\120\81\123\240\94\12", "\22\153\48\107\108\23\35"))) then
		return;
	end
	local solo = cur['Solo'];
	if (type(solo) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\26\132\185\22\122", "\137\110\229\219\122\31\21\33")) then
		return;
	end
	local myChair = getMyChair();
	if (solo['Chair'] and (solo['Chair'] == myChair)) then
		return;
	end
	if (solo['UserId'] and (solo['UserId'] == LocalPlayer['UserId'])) then
		return;
	end
	local soloKey = tostring((cur['Session'] and cur['Session']['Id']) or "s") .. "_" .. tostring(solo['Slot'] or solo['Chair'] or LUAOBFUSACTOR_DECRYPT_STR_0("\9\178\52\116", "\30\122\221\88\27\86\43\68"));
	local count = State['SoloThrowsByKey'][soloKey] or 0;
	local maxPerSolo = (ConfigMod and ConfigMod['Throws'] and tonumber(ConfigMod['Throws'].PerSolo)) or 4;
	if (count >= maxPerSolo) then
		return;
	end
	local okT = tossFreeItem(LUAOBFUSACTOR_DECRYPT_STR_0("\30\36\228\145\61\58", "\230\88\72\139"));
	if okT then
		State['SoloThrowsByKey'][soloKey] = count + 1;
	end
end
local lastFarmStepAt = 0;
local lastActivityAt = 0;
local lastWeeklyAt = 0;
local lastRoseTryAt = 0;
local lastStatusAt = 0;
local farmBusy = false;
trackConn(RunService['Heartbeat']:Connect(function()
	if State['Unloaded'] then
		return;
	end
	local now = os.clock();
	local ch = LocalPlayer['Character'];
	local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\90\161\27\26\13\7\81\118", "\56\18\212\118\123\99\104"));
	if hum then
		if State['WalkSpeedOn'] then
			hum['WalkSpeed'] = State['WalkSpeedVal'];
		end
		if State['JumpPowerOn'] then
			hum['UseJumpPower'] = true;
			hum['JumpPower'] = State['JumpPowerVal'];
		end
	end
	if State['AutoVoteOn'] then
		tryAutoVote();
	end
	if (State['AutoSeatFarmOn'] and not farmBusy and ((now - lastFarmStepAt) >= 1.4)) then
		lastFarmStepAt = now;
		farmBusy = true;
		task.spawn(function()
			pcall(tryJoinOrSwitchChairNow);
			farmBusy = false;
		end);
	elseif (State['AutoUpgradeDiff'] and not State['AutoSeatFarmOn'] and not farmBusy and ((now - lastFarmStepAt) >= 3)) then
		lastFarmStepAt = now;
		local myChair, myEntry = getMyChair();
		local phase = getPhase();
		if (myChair and myEntry and (phase ~= LUAOBFUSACTOR_DECRYPT_STR_0("\46\236\234\213\208\204\19\224\246\212", "\190\126\137\152\179\191"))) then
			local wanted = resolveWantedDifficulty();
			if (myEntry['Difficulty'] ~= wanted) then
				farmBusy = true;
				task.spawn(function()
					callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\27\7\102\239\163\70\46\11\113\222\166\84\49", "\32\72\98\18\171\202"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\0\129\52\114\254\7\157\62\96\238", "\151\100\232\82\20")]=wanted});
					farmBusy = false;
				end);
			end
		end
	end
	if (State['AutoFreeRoseOn'] and ((now - lastRoseTryAt) >= 2.7)) then
		lastRoseTryAt = now;
		task.spawn(function()
			pcall(tryAutoFreeRose);
		end);
	end
	if (State['AntiAfkOn'] and ((now - lastActivityAt) >= 25)) then
		lastActivityAt = now;
		task.spawn(function()
			callAction(LUAOBFUSACTOR_DECRYPT_STR_0("\94\218\226\1\105\208\226\17", "\104\31\185\150"), {n=4});
		end);
	end
	if (State['AutoClaimWeeklyOn'] and ((now - lastWeeklyAt) >= 12)) then
		lastWeeklyAt = now;
		task.spawn(function()
			pcall(tryAutoClaimWeekly);
		end);
	end
	if ((now - lastStatusAt) >= 0.25) then
		lastStatusAt = now;
		local phase = getPhase();
		local myChair, myEntry = getMyChair();
		local myState = getMyState();
		local prof = getProfile();
		local cash = (prof and tonumber(prof.JazzCash)) or 0;
		local rep = (prof and tonumber(prof.Reputation)) or 0;
		local rank = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\246\155\192\200\213\205\238\203", "\160\188\217\147\151\135\172\128")) or LUAOBFUSACTOR_DECRYPT_STR_0("\34\200\3\249\57\192\14\211", "\169\111\189\112\144\90");
		local run = getActiveGameplayRun();
		local curSong = (StateMod and StateMod['Current'] and StateMod['Current']['Session'] and StateMod['Current']['Session']['SongId']) or LUAOBFUSACTOR_DECRYPT_STR_0("\227\140\43\168", "\226\173\227\69\205\223\224\105");
		setStatus(rhythmMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\29\45\98\71\143\51\81\42\49\1\138\31\24\34\98\125\195\18\91\53\49\1\138\31\24\34\98\30\220", "\123\56\94\66\59\175"), (State['AutoPlayOn'] and ((run and LUAOBFUSACTOR_DECRYPT_STR_0("\202\111\82\216\51\208\166", "\225\154\35\19\129\122\158")) or LUAOBFUSACTOR_DECRYPT_STR_0("\123\50\198\114\209", "\84\58\96\139\55\149\135\176"))) or LUAOBFUSACTOR_DECRYPT_STR_0("\58\59\175\5", "\94\115\95\195\96\46\175"), State.NotesHitSession, State.FlicksHitSession, State.LastNoteInfo));
		setStatus(improvMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\6\88\127\33\110\30\147\249\79\78\101\120\61\109\155\160\109\68\43\56\61\119\194\228", "\128\35\43\95\93\78\77\231"), (State['AutoImprovOn'] and LUAOBFUSACTOR_DECRYPT_STR_0("\139\51", "\201\196\125\86\84\119\30")) or LUAOBFUSACTOR_DECRYPT_STR_0("\236\232\2", "\223\163\142\100"), IMPROV_STYLES[State['ImprovStyleIdx']] or LUAOBFUSACTOR_DECRYPT_STR_0("\177\1\202\191\191", "\216\226\118\163\209"), State.ImprovNotesSession));
		setStatus(farmMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\251\227\91\29\23\83\55\191\249\9\91\18\99\127\246\181\8\72\23\108\127\251\227", "\95\222\144\123\97\55\16"), (State['AutoSeatFarmOn'] and LUAOBFUSACTOR_DECRYPT_STR_0("\63\165\136\110\202\55\163", "\131\121\228\218\35")) or myState, tostring(myChair or LUAOBFUSACTOR_DECRYPT_STR_0("\247\223\44\4", "\123\185\176\66\97\25")), tostring((myEntry and myEntry['Difficulty']) or resolveWantedDifficulty()), State.FarmNote));
		setStatus(voteMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\248\7\24\66\16\117\29\34\136\19\89\98\26\33\95\107\141\28\89\77\85\25\87\37\205\85\92\66", "\81\168\111\121\49\117\79\56"), phase, tostring(curSong), (State['AutoVoteOn'] and LUAOBFUSACTOR_DECRYPT_STR_0("\230\63\209\153", "\214\167\106\133")) or LUAOBFUSACTOR_DECRYPT_STR_0("\4\57\66\90\53\115", "\185\73\88\44\47\84\31")));
		setStatus(crowdMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\174\197\31\165\225\240\155\210\64\229\192\191\148\151\56\161\193\237\129\210\8\179\137\186\155", "\159\232\183\122\192\179"), (State['AutoFreeRoseOn'] and LUAOBFUSACTOR_DECRYPT_STR_0("\5\7\156\14", "\65\68\82\200")) or LUAOBFUSACTOR_DECRYPT_STR_0("\10\86\116", "\30\69\48\18\64\175\175"), (State['UnlockBarriersOn'] and LUAOBFUSACTOR_DECRYPT_STR_0("\197\34\19\227\56\251\41\27", "\91\144\76\127\140")) or LUAOBFUSACTOR_DECRYPT_STR_0("\204\7\69\42\214\190", "\176\128\104\38\65\179\218\181")));
		setStatus(moveMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\231\247\152\80\195\132\222\85\250\244\152\80\195\132\222\85\254\203\193\25\217\212\152\80\195", "\117\176\164\162"), (State['WalkSpeedOn'] and tostring(State.WalkSpeedVal)) or LUAOBFUSACTOR_DECRYPT_STR_0("\213\148", "\25\228\162\101\144\186"), (State['JumpPowerOn'] and tostring(State.JumpPowerVal)) or LUAOBFUSACTOR_DECRYPT_STR_0("\29\102", "\132\40\86\217\110\146"), (State['NoclipOn'] and LUAOBFUSACTOR_DECRYPT_STR_0("\81\229", "\62\30\171\71\220\199\19\156")) or LUAOBFUSACTOR_DECRYPT_STR_0("\111\67\170", "\45\32\37\204\86\61\169\79")));
		setStatus(sessMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\118\84\22\180\239\57\81\21\25\252\135\121\69\15\64\184\245\52\16\70\76\252\169\60\101\93\4\175\176\38\16\70", "\28\53\53\101\220\213"), cash, rep, tostring(rank), phase));
	end
end));
task.defer(function()
	if ((type(isfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\11\73\6\66\78\168\95\209", "\191\109\60\104\33\58\193\48")) and (type(readfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\129\194\22\228\147\222\23\233", "\135\231\183\120"))) then
		local okE, ex = pcall(isfile, AUTOLOAD_FILE);
		if (okE and ex) then
			local okR, txt = pcall(readfile, AUTOLOAD_FILE);
			local slotNum = (okR and tonumber(txt)) or nil;
			if (slotNum and (slotNum >= 1) and (slotNum <= 5)) then
				State['ConfigSlotIdx'] = slotNum;
				loadConfigSlot(slotNum);
			end
		end
	end
end);
hub:OnUnload(function()
	State['Unloaded'] = true;
	State['AutoPlayOn'] = false;
	State['AutoImprovOn'] = false;
	State['AutoSeatFarmOn'] = false;
	State['AutoVoteOn'] = false;
	State['AutoClaimWeeklyOn'] = false;
	State['AntiAfkOn'] = false;
	State['AutoFreeRoseOn'] = false;
	releaseAllAutoLanes();
	clearSelfPartsCache();
	for i = 1, #conns do
		pcall(function()
			conns[i]:Disconnect();
		end);
	end
	table.clear(conns);
	applyBarriers(false);
	applyFullbright(false);
	if (savedCameraFov and Workspace['CurrentCamera']) then
		Workspace['CurrentCamera']['FieldOfView'] = savedCameraFov;
		savedCameraFov = nil;
	end
	local ch = LocalPlayer['Character'];
	local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\206\31\65\229\59\21\160\226", "\201\134\106\44\132\85\122"));
	if hum then
		hum['WalkSpeed'] = 16;
		hum['JumpPower'] = 50;
	end
	for p in pairs(savedPartsCollide) do
		if (p and p['Parent']) then
			p['CanCollide'] = true;
		end
	end
	table.clear(savedPartsCollide);
	if genv then
		genv['_CiemnyJBSUnload'] = nil;
		genv['_CiemnyJBSApi'] = nil;
	end
	if (sharedTable['__CiemnyActiveHub'] == hub) then
		sharedTable['__CiemnyActiveHub'] = nil;
	end
	restoreCap();
end);
if genv then
	genv._CiemnyJBSUnload = function()
		hub:Unload();
	end;
	genv['_CiemnyJBSApi'] = {[LUAOBFUSACTOR_DECRYPT_STR_0("\5\24\118\43\4", "\67\86\108\23\95\97\108\168")]=State,[LUAOBFUSACTOR_DECRYPT_STR_0("\145\49\126\15\162\55", "\48\196\88\44\106\196\68\181")]=uiRefs,[LUAOBFUSACTOR_DECRYPT_STR_0("\177\222\202\38\179\168\173\56", "\76\226\191\188\67\224\196\194")]=saveConfigSlot,[LUAOBFUSACTOR_DECRYPT_STR_0("\245\39\6\244\206\213\39\19", "\157\185\72\103\144")]=loadConfigSlot,[LUAOBFUSACTOR_DECRYPT_STR_0("\110\186\158\114\143\176\84\182\169\123\184", "\209\57\211\234\26\200")]=withGameCap};
end
restoreCap();
print(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\58\205\175\132\93\220\24\128\177\149\86\239\65\228\167\155\74\146\35\207\168\133\16\225\8\195\179\141\81\198\14\220\230\151\21\193\65\194\169\128\84\215\5\142\165\141\85\211\15\194\191\207", "\178\97\174\198\225\48"), HUB_VERSION));
