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
local HUB_VERSION = LUAOBFUSACTOR_DECRYPT_STR_0("\123\131\122\139\172", "\156\67\173\74\165");
local Players = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\4\187\72\15\185\52\85", "\38\84\215\41\118\220\70"));
local RunService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\98\3\44\33\251\66\0\43\17\251", "\158\48\118\66\114"));
local UserInputService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\158\55\21\36\90\171\235\190\48\35\51\97\179\242\168\33", "\155\203\68\112\86\19\197"));
local CollectionService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\101\210\58\240\69\123\241\241\73\211\5\249\82\110\236\251\67", "\152\38\189\86\156\32\24\133"));
local ReplicatedStorage = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\206\82\183\74\245\84\166\82\249\83\148\82\243\69\166\65\249", "\38\156\55\199"));
local Workspace = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\159\114\110\35\0\100\251\64\173", "\35\200\29\28\72\115\20\154"));
local Lighting = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\53\182\214\215\153\37\58\30", "\84\121\223\177\191\237\76"));
local HttpService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\147\66\221\176\9\85\34\215\178\85\204", "\161\219\54\169\192\90\48\80"));
local TeleportService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\125\71\12\32\89\77\18\49\122\71\18\51\64\65\5", "\69\41\34\96"));
local TweenService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\136\212\210\15\12\24\185\209\193\3\1\46", "\75\220\163\183\106\98"));
local VirtualUser = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\52\179\153\35\204\3\182\190\36\220\16", "\185\98\218\235\87"));
local LocalPlayer = Players['LocalPlayer'];
local function restoreCap()
	if (type(setthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\205\41\41\229\202\163\196\50", "\202\171\92\71\134\190")) then
		pcall(setthreadidentity, 8);
	end
end
local function callGame(fn, ...)
	local prev = ((type(getthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\47\212\34\139\61\200\35\134", "\232\73\161\76")) and getthreadidentity()) or 8;
	if (type(setthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\189\204\76\94\10\178\214\76", "\126\219\185\34\61")) then
		pcall(setthreadidentity, 2);
	end
	local res = {pcall(fn, ...)};
	if (type(setthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\10\219\80\113\106\126\252\233", "\135\108\174\62\18\30\23\147")) then
		pcall(setthreadidentity, prev);
	end
	if res[1] then
		return unpack(res, 2);
	end
	return nil;
end
local function safeRequire(inst)
	if (not inst or not inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\155\230\46\222\20\171\0\196\164\224\58\223", "\167\214\137\74\171\120\206\83"))) then
		return nil;
	end
	return callGame(require, inst);
end
restoreCap();
local genv = ((type(getgenv) == LUAOBFUSACTOR_DECRYPT_STR_0("\141\229\60\94\236\174\132\254", "\199\235\144\82\61\152")) and getgenv()) or nil;
if (genv and (type(genv._CiemnyMM2Unload) == LUAOBFUSACTOR_DECRYPT_STR_0("\1\3\183\40\19\31\182\37", "\75\103\118\217"))) then
	pcall(genv._CiemnyMM2Unload);
	genv['_CiemnyMM2Unload'] = nil;
end
local HubUI = (genv and genv['_CiemnyHubUI']) or _G['_CiemnyHubUI'] or nil;
if not HubUI then
	HubUI = assert(loadstring(game:HttpGet(REPO_BASE .. LUAOBFUSACTOR_DECRYPT_STR_0("\196\91\98\17\246\11\206\26\124\1\184", "\126\167\52\16\116\217"))))();
end
local hub = HubUI.CreateHub({[LUAOBFUSACTOR_DECRYPT_STR_0("\239\47\45\133\135\17\243\218\58", "\156\168\78\64\224\212\121")]=LUAOBFUSACTOR_DECRYPT_STR_0("\42\251\183\202\2\252\229\227\30\253\177\203\21\247\229\156", "\174\103\142\197"),[LUAOBFUSACTOR_DECRYPT_STR_0("\96\45\77\43\44\81\246", "\152\54\72\63\88\69\62")]=HUB_VERSION,[LUAOBFUSACTOR_DECRYPT_STR_0("\243\209\231\114\213\201\235", "\60\180\164\142")]=LUAOBFUSACTOR_DECRYPT_STR_0("\123\87\0\36\41\244\58\77\92\34\60\46", "\114\56\62\101\73\71\141"),[LUAOBFUSACTOR_DECRYPT_STR_0("\156\224\200\199\183\251\223\237\182\255\210\208\189", "\164\216\137\187")]=LUAOBFUSACTOR_DECRYPT_STR_0("\217\180\36\149\254\219\57\139\227\104", "\107\178\134\81\210\198\158")});
if not hub then
	return;
end
local ModulesFolder = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\21\1\134\211\166\61\29", "\202\88\110\226\166"));
local ClientServicesFolder = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\224\3\139\242\196\215\60\135\229\220\202\12\135\228", "\170\163\111\226\151"));
local RemotesFolder = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\35\53\191\55\90\50\58", "\73\113\80\210\88\46\87"));
local GameplayRemotes = RemotesFolder and RemotesFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\166\45\192\23\247\141\45\212", "\135\225\76\173\114"));
local CurrentRoundClient = ModulesFolder and safeRequire(ModulesFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\57\248\170\162\169\179\179\40\226\173\190\168\158\171\19\232\182\164", "\199\122\141\216\208\204\221")));
local WeaponServiceMod = ClientServicesFolder and safeRequire(ClientServicesFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\154\216\17\224\119\248\158\216\2\230\113\245\168", "\150\205\189\112\144\24")));
local GetCurrentPlayerData = GameplayRemotes and GameplayRemotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\2\129\171\111\17\154\3\21\43\144\143\64\5\145\20\2\1\133\171\77", "\112\69\228\223\44\100\232\113"));
local PlayerDataChanged = GameplayRemotes and GameplayRemotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\228\19\6\202\179\110\162\213\11\6\240\190\125\136\211\26\3", "\230\180\127\103\179\214\28"));
local CoinCollectedRemote = GameplayRemotes and GameplayRemotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\175\10\86\72\199\78\236\128\0\92\82\225\69", "\128\236\101\63\38\132\33"));
local CoinsStartedRemote = GameplayRemotes and GameplayRemotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\143\166\24\74\165\216\219\173\187\5\65\178", "\175\204\201\113\36\214\139"));
local HAS_DRAWING = ((type(Drawing) == LUAOBFUSACTOR_DECRYPT_STR_0("\83\205\55\208\1", "\100\39\172\85\188")) or (type(Drawing) == LUAOBFUSACTOR_DECRYPT_STR_0("\184\107\188\146\55\172\108\184", "\83\205\24\217\224"))) and (type(Drawing.new) == LUAOBFUSACTOR_DECRYPT_STR_0("\224\208\195\62\242\204\194\51", "\93\134\165\173"));
local AIM_MODES = {LUAOBFUSACTOR_DECRYPT_STR_0("\140\223\227\130\18\203\190\122", "\30\222\146\161\162\90\174\210"),LUAOBFUSACTOR_DECRYPT_STR_0("\194\91\126\74\192\95\101\3\245\94\117\14", "\106\133\46\16"),LUAOBFUSACTOR_DECRYPT_STR_0("\121\44\100\253\67\83", "\32\56\64\19\156\58")};
local TARGET_PARTS = {LUAOBFUSACTOR_DECRYPT_STR_0("\111\216\245\83\72\198\143\72\219\234", "\224\58\168\133\54\58\146"),LUAOBFUSACTOR_DECRYPT_STR_0("\113\83\74\249", "\107\57\54\43\157\21\230\231"),LUAOBFUSACTOR_DECRYPT_STR_0("\243\158\28\244\183\211\198\223\185\30\250\173\236\206\201\159", "\175\187\235\113\149\217\188")};
local ESP_MODES = {LUAOBFUSACTOR_DECRYPT_STR_0("\30\160\153\73\240\57\51\124\140\137\77\238\106", "\24\92\207\225\44\131\25"),LUAOBFUSACTOR_DECRYPT_STR_0("\100\221\180\85\91\95\68\203\189\95", "\29\43\179\216\44\123"),LUAOBFUSACTOR_DECRYPT_STR_0("\146\215\44\85\253\250\40\77\176\202", "\44\221\185\64")};
local BOX_STYLES = {LUAOBFUSACTOR_DECRYPT_STR_0("\34\232\90\81\118\19", "\19\97\135\40\63"),LUAOBFUSACTOR_DECRYPT_STR_0("\136\73\63\55", "\81\206\60\83\91\79"),LUAOBFUSACTOR_DECRYPT_STR_0("\97\173\214", "\196\46\203\176\18\79\163\45")};
local COLOR_PRESETS = {{[LUAOBFUSACTOR_DECRYPT_STR_0("\150\35\115\27", "\143\216\66\30\126\68\155")]=LUAOBFUSACTOR_DECRYPT_STR_0("\137\209\15\206\215\227\249\228\165\198", "\129\202\168\109\171\165\195\183"),[LUAOBFUSACTOR_DECRYPT_STR_0("\0\74\62\223\214\0", "\134\66\56\87\184\190\116")]=0.04,[LUAOBFUSACTOR_DECRYPT_STR_0("\31\62\7\175\11\234\50\33", "\85\92\81\105\219\121\139\65")]=0.22,[LUAOBFUSACTOR_DECRYPT_STR_0("\206\178\68", "\191\157\211\48\37\28")]=0.45,[LUAOBFUSACTOR_DECRYPT_STR_0("\235\22\250\8", "\90\191\127\148\124")]=Color3.fromRGB(205, 190, 255),[LUAOBFUSACTOR_DECRYPT_STR_0("\89\138\44", "\119\24\231\78")]=Color3.fromRGB(140, 125, 210),[LUAOBFUSACTOR_DECRYPT_STR_0("\173\56\177", "\113\226\77\197\42\188\32")]=Color3.fromRGB(165, 150, 235),[LUAOBFUSACTOR_DECRYPT_STR_0("\25\26\251\182\49", "\213\90\118\148")]=20.5},{[LUAOBFUSACTOR_DECRYPT_STR_0("\117\47\185\83", "\45\59\78\212\54")]=LUAOBFUSACTOR_DECRYPT_STR_0("\61\95\135\133\143\41\165\228\80\102\150\153\150\34\168", "\144\112\54\227\235\230\78\205"),[LUAOBFUSACTOR_DECRYPT_STR_0("\145\58\6\251\216\79", "\59\211\72\111\156\176")]=-0.02,[LUAOBFUSACTOR_DECRYPT_STR_0("\109\136\237\57\92\134\240\57", "\77\46\231\131")]=0.28,[LUAOBFUSACTOR_DECRYPT_STR_0("\137\85\162", "\32\218\52\214")]=0.35,[LUAOBFUSACTOR_DECRYPT_STR_0("\122\30\63\188", "\58\46\119\81\200\145\208\37")]=Color3.fromRGB(185, 155, 255),[LUAOBFUSACTOR_DECRYPT_STR_0("\10\129\50", "\86\75\236\80\204\201\221")]=Color3.fromRGB(115, 90, 175),[LUAOBFUSACTOR_DECRYPT_STR_0("\93\84\99", "\235\18\33\23\229\158")]=Color3.fromRGB(130, 105, 200),[LUAOBFUSACTOR_DECRYPT_STR_0("\115\182\206\184\91", "\219\48\218\161")]=22},{[LUAOBFUSACTOR_DECRYPT_STR_0("\202\112\113\76", "\128\132\17\28\41\187\47")]=LUAOBFUSACTOR_DECRYPT_STR_0("\38\61\10\62\88\15\114\53\47\83\18\55\18", "\61\97\82\102\90"),[LUAOBFUSACTOR_DECRYPT_STR_0("\142\60\162\76\207\67", "\105\204\78\203\43\167\55\126")]=0.06,[LUAOBFUSACTOR_DECRYPT_STR_0("\134\165\45\10\1\5\212\69", "\49\197\202\67\126\115\100\167")]=0.18,[LUAOBFUSACTOR_DECRYPT_STR_0("\4\90\203", "\62\87\59\191\73\224\54")]=0.42,[LUAOBFUSACTOR_DECRYPT_STR_0("\211\11\244\221", "\169\135\98\154")]=Color3.fromRGB(255, 225, 175),[LUAOBFUSACTOR_DECRYPT_STR_0("\234\122\38", "\168\171\23\68\52\157\83")]=Color3.fromRGB(200, 165, 115),[LUAOBFUSACTOR_DECRYPT_STR_0("\219\100\225", "\231\148\17\149\205\69\77")]=Color3.fromRGB(235, 195, 145),[LUAOBFUSACTOR_DECRYPT_STR_0("\163\171\200\248\92", "\159\224\199\167\155\55")]=17.4},{[LUAOBFUSACTOR_DECRYPT_STR_0("\217\242\49\215", "\178\151\147\92")]=LUAOBFUSACTOR_DECRYPT_STR_0("\173\239\79\38\27\79\58\165\254\73", "\26\236\157\44\82\114\44"),[LUAOBFUSACTOR_DECRYPT_STR_0("\8\60\220\92\34\58", "\59\74\78\181")]=0.08,[LUAOBFUSACTOR_DECRYPT_STR_0("\6\222\84\78\161\36\194\78", "\211\69\177\58\58")]=0.16,[LUAOBFUSACTOR_DECRYPT_STR_0("\132\228\109", "\171\215\133\25\149\137")]=0.25,[LUAOBFUSACTOR_DECRYPT_STR_0("\213\193\60\238", "\34\129\168\82\154\143\80\156")]=Color3.fromRGB(195, 235, 255),[LUAOBFUSACTOR_DECRYPT_STR_0("\164\191\49", "\233\229\210\83\107\40\46")]=Color3.fromRGB(155, 200, 235),[LUAOBFUSACTOR_DECRYPT_STR_0("\238\87\38", "\101\161\34\82\182")]=Color3.fromRGB(185, 225, 255),[LUAOBFUSACTOR_DECRYPT_STR_0("\203\1\86\253\208", "\78\136\109\57\158\187\130\226")]=13},{[LUAOBFUSACTOR_DECRYPT_STR_0("\16\62\244\244", "\145\94\95\153")]=LUAOBFUSACTOR_DECRYPT_STR_0("\203\196\22\199\79\185\233\141\48\212\87", "\215\157\173\116\181\46"),[LUAOBFUSACTOR_DECRYPT_STR_0("\23\166\130\245\210\33", "\186\85\212\235\146")]=0.1,[LUAOBFUSACTOR_DECRYPT_STR_0("\225\142\24\234\43\239\75\214", "\56\162\225\118\158\89\142")]=0.14,[LUAOBFUSACTOR_DECRYPT_STR_0("\111\4\212", "\184\60\101\160\207\66")]=0.6,[LUAOBFUSACTOR_DECRYPT_STR_0("\5\139\114\168", "\220\81\226\28")]=Color3.fromRGB(255, 255, 255),[LUAOBFUSACTOR_DECRYPT_STR_0("\50\216\128", "\167\115\181\226\155\138")]=Color3.fromRGB(215, 215, 225),[LUAOBFUSACTOR_DECRYPT_STR_0("\205\55\243", "\166\130\66\135\60\27\17")]=Color3.fromRGB(235, 235, 240),[LUAOBFUSACTOR_DECRYPT_STR_0("\103\70\193\118\59", "\80\36\42\174\21")]=12.5},{[LUAOBFUSACTOR_DECRYPT_STR_0("\96\17\58\127", "\26\46\112\87")]=LUAOBFUSACTOR_DECRYPT_STR_0("\154\54\184\96\176\178", "\212\217\67\203\20\223\223\37"),[LUAOBFUSACTOR_DECRYPT_STR_0("\152\159\161\213\178\153", "\178\218\237\200")]=0.05,[LUAOBFUSACTOR_DECRYPT_STR_0("\149\186\232\196\164\180\245\196", "\176\214\213\134")]=0.15,[LUAOBFUSACTOR_DECRYPT_STR_0("\199\172\162", "\57\148\205\214\180\200\54")]=0.3,[LUAOBFUSACTOR_DECRYPT_STR_0("\38\244\59\32", "\22\114\157\85\84")]=Color3.fromRGB(220, 210, 255),[LUAOBFUSACTOR_DECRYPT_STR_0("\229\198\17", "\200\164\171\115\164\61\150")]=Color3.fromRGB(180, 180, 200),[LUAOBFUSACTOR_DECRYPT_STR_0("\145\225\23", "\227\222\148\99\37")]=Color3.fromRGB(200, 200, 215),[LUAOBFUSACTOR_DECRYPT_STR_0("\16\94\93\245\242", "\153\83\50\50\150")]=12}};
local ROLE_COLORS = {[LUAOBFUSACTOR_DECRYPT_STR_0("\112\99\97\24\118\185\72\79", "\45\61\22\19\124\19\203")]=Color3.fromRGB(255, 65, 85),[LUAOBFUSACTOR_DECRYPT_STR_0("\242\26\8\231\11\118\191", "\217\161\114\109\149\98\16")]=Color3.fromRGB(70, 165, 255),[LUAOBFUSACTOR_DECRYPT_STR_0("\58\37\42\115", "\20\114\64\88\28\220")]=Color3.fromRGB(95, 210, 255),[LUAOBFUSACTOR_DECRYPT_STR_0("\24\15\220\187\251\213\179\37", "\221\81\97\178\212\152\176")]=Color3.fromRGB(95, 235, 145),[LUAOBFUSACTOR_DECRYPT_STR_0("\233\226\28\255", "\122\173\135\125\155")]=Color3.fromRGB(155, 160, 175)};
local State = {[LUAOBFUSACTOR_DECRYPT_STR_0("\177\207\12\182\62\53\205\128", "\168\228\161\96\217\95\81")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\232\216\34\89\33\67\250\216\35\121\33\86\217\221\43\88", "\55\187\177\78\60\79")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\30\199\83\238\72\219\161\36\195\121\196\112", "\224\77\174\63\139\38\175")]=220,[LUAOBFUSACTOR_DECRYPT_STR_0("\183\72\84\43\138\85\107\38\139\86\126\1\178", "\78\228\33\56")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\253\119\190\6\139\218\87\181\13\138\220\123\148\44\179", "\229\174\30\210\99")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\40\228\138\84\227\41\17\18\249\165\89\236\51\58\30", "\89\123\141\230\49\141\93")]=100,[LUAOBFUSACTOR_DECRYPT_STR_0("\192\120\250\9\30\94\197\120\229\47\24\79\240\122", "\42\147\17\150\108\112")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\60\175\33\122\233\252\59\167\63\120\226\252\63\167\63\107\206\236\23", "\136\111\198\77\31\135")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\49\0\171\83\179\240\36\161\13\29\180\100\184\224\30\187\7\10\179\83\185", "\201\98\105\199\54\221\132\119")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\138\5\143\36\12\33\128\184\31\151\21\3\39\171\188\24", "\204\217\108\227\65\98\85")]=LUAOBFUSACTOR_DECRYPT_STR_0("\112\204\251\224", "\160\62\163\149\133\76"),[LUAOBFUSACTOR_DECRYPT_STR_0("\247\169\0\45\204\194\133\3\46\193\218\165\9", "\163\182\192\109\79")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\21\47\13\237\250\48\35\41\196\237", "\149\84\70\96\160")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\25\15\0\222\53\9\2\249\48", "\141\88\102\109")]=4,[LUAOBFUSACTOR_DECRYPT_STR_0("\146\90\199\86\53\11", "\161\211\51\170\16\122\93\53")]=160,[LUAOBFUSACTOR_DECRYPT_STR_0("\200\166\189\63\221\129\132", "\72\155\206\210")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\118\104\81\10\58\69\110\121\29", "\83\38\26\52\110")]=95,[LUAOBFUSACTOR_DECRYPT_STR_0("\121\2\51\73\107\31\40\73\76\58\50\84\92", "\38\56\119\71")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\210\250\76\217\2\68\242\237\127\195\43", "\54\147\143\56\182\69")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\250\128\236\93\248\195\143\204\65\208\194\160\235", "\191\182\225\159\41")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\7\19\59\65\172\149\195\41\38\58\76\170\147", "\162\75\114\72\53\235\231")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\167\53\72\238\114\23\158\61\97\236\82\0\128\57\64", "\98\236\92\36\130\51")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\133\12\30\187\119\169\187\55\161", "\80\196\121\108\218\37\200\213")]=14,[LUAOBFUSACTOR_DECRYPT_STR_0("\33\102\22\112\110\31\159\9\99\41\113\66\8\143", "\234\96\19\98\31\43\110")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\53\22\94\194\162\102\191\14\13\93\208\141\123\134", "\235\102\127\50\167\204\18")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\123\168\249\47\101\34\92\132\251\34\70\34\85\165", "\78\48\193\149\67\36")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\28\31\147\12\114\36\31\130\57\85", "\33\80\126\224\120")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\192\169\16\208\104\228\186\12\211\125\248", "\60\140\200\99\164")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\164\251\13\40\132\134\230\9\3\172\134\246\8\35\166", "\194\231\148\100\70")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\101\67\200\173\208\201\84\65\242\179\243\205\66", "\168\38\44\161\195\150")]=24,[LUAOBFUSACTOR_DECRYPT_STR_0("\163\243\139\120\18\233\177\58\137\241\139\98", "\118\224\156\226\22\80\136\214")]=40,[LUAOBFUSACTOR_DECRYPT_STR_0("\108\225\90\140\75\254\112\142\100\239\75\141", "\224\34\142\57")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\236\162\214\216\103\222\83\44\223\160\227\200\127\253", "\110\190\199\165\189\19\145\61")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\251\229\99\225\170\193\209\206\121\233\137\203\223\239", "\167\186\139\23\136\235")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\57\186\129\3\9\129\128\4\9\135\135\24\20\177", "\109\122\213\232")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\205\248\171\62\253\218\163\40\220\248\183\62\234", "\80\142\151\194")]=40,[LUAOBFUSACTOR_DECRYPT_STR_0("\39\207\115\126\6\213\114\88\55\206\126\95\49\201\98\66\7", "\44\99\166\23")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\90\246\59\59\18\167\104\254\63\51\0\176\121\231", "\196\28\151\73\86\83")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\213\2\59\29\177\76\25\98\230\16\7\31\150\93", "\22\147\99\73\112\226\56\120")]=LUAOBFUSACTOR_DECRYPT_STR_0("\145\113\238\240", "\237\216\21\130\149"),[LUAOBFUSACTOR_DECRYPT_STR_0("\167\93\79\122\190\200\92\142\75\91", "\62\226\46\63\63\208\169")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\192\10\69\174\16\9\42\119\225\1", "\62\133\121\53\227\127\109\79")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\53\7\34\215\217\182\145\4\13\62\240\255\170\186", "\194\112\116\82\149\182\206")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\28\187\92\59\200\227\3\42", "\110\89\200\44\120\160\130")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\142\208\91\103\81\88\52\90\184", "\45\203\163\43\38\35\42\91")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\247\150\204\11\142\173\81\246\128\221\39", "\52\178\229\188\67\231\201")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\4\82\64\41\246\68\7\40\82\68", "\67\65\33\48\100\151\60")]=1500,[LUAOBFUSACTOR_DECRYPT_STR_0("\250\244\190\252\225\222\240\160\251\252\202\233\186", "\147\191\135\206\184")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\163\61\168\228\203\67\151\138\41\164\205\221\87", "\210\228\72\198\161\184\51")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\21\70\250\30\86\221\38\108\253\17\113\194\51\77", "\174\86\41\147\112\19")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\120\15\129\4\55\42\31\170\89\12\136\15", "\203\59\96\237\107\69\111\113")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\7\25\160\238\35\192\197\33\5\169\245\24\244\207", "\183\68\118\204\129\81\144")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\45\162\124\235\25\161\1\163\100\246\10\145\26\158\100\225\27", "\226\110\205\16\132\107")]=4,[LUAOBFUSACTOR_DECRYPT_STR_0("\200\204\236\214\83\216\194\244\234\85\238\211", "\33\139\163\128\185")]=4,[LUAOBFUSACTOR_DECRYPT_STR_0("\116\87\8\209\69\108\13\208\67\106", "\190\55\56\100")]=205,[LUAOBFUSACTOR_DECRYPT_STR_0("\117\160\48\17\1\215\250\88\187\27", "\147\54\207\92\126\115\131")]=190,[LUAOBFUSACTOR_DECRYPT_STR_0("\46\62\57\114\31\74\4\63\33\95", "\30\109\81\85\29\109")]=255,[LUAOBFUSACTOR_DECRYPT_STR_0("\220\126\88\185\36\253\240\240\114\95\158\57\203\238", "\156\159\17\52\214\86\190")]=20,[LUAOBFUSACTOR_DECRYPT_STR_0("\141\224\177\179\188\193\178\154\161\232", "\220\206\143\221")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\160\104\33\27\218\222\219\129\117\57", "\178\230\29\77\119\184\172")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\205\140\11\2\82\246\244\188\6\30\115", "\152\149\222\106\123\23")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\254\51\229\87\186\208\0\249\85\154\211", "\213\189\70\150\35")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\108\64\103\28\64\88\82\7\89\99\117\4", "\104\47\53\20")]=90,[LUAOBFUSACTOR_DECRYPT_STR_0("\148\77\141\23\143\31\166\73\133\51\178", "\111\195\44\225\124\220")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\239\71\12\120\152\187\221\67\4\69\170\167", "\203\184\38\96\19\203")]=20,[LUAOBFUSACTOR_DECRYPT_STR_0("\19\102\116\81\254\54\100\124\83\225\55", "\174\89\19\25\33")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\5\7\95\94\199\136\28\42\0\100\79\251", "\107\79\114\50\46\151\231")]=60,[LUAOBFUSACTOR_DECRYPT_STR_0("\23\169\182\37\131\41\152\206", "\160\89\198\213\73\234\89\215")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\110\125\173\209\203", "\165\40\17\212\158")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\195\213\17\0\54\224\220\12", "\70\133\185\104\83")]=48,[LUAOBFUSACTOR_DECRYPT_STR_0("\37\75\80\35\239\8\76\74\45\230\10", "\169\100\37\36\74")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\51\130\174\85\3\147\167\84\48\139\163\73\5\149\140\81\13\130", "\48\96\231\194")]="",[LUAOBFUSACTOR_DECRYPT_STR_0("\238\86\7\35\30\252\186\145\201\78\7\34\23", "\227\168\58\110\77\121\184\207")]=3,[LUAOBFUSACTOR_DECRYPT_STR_0("\87\51\176\80\151\215\120\171\124\19\177", "\197\27\92\223\32\209\187\17")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\37\83\202\245\4\126\192\239\10\73\198", "\155\99\63\163")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\164\221\168\131\190\165\128\222\179\153", "\228\226\177\193\237\217")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\18\188\42\232\51\145\47\234\21\179\55\239\34\181", "\134\84\208\67")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\50\185\146\83\55\163\130\91\22\137\136\93\17\160\131\88", "\60\115\204\230")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\195\53\239\119\226\30\226\99\243", "\16\135\90\139")]=15,[LUAOBFUSACTOR_DECRYPT_STR_0("\125\122\0\58\64\93\108\81\94\19\62\94", "\24\52\20\102\83\46\52")]=false};
local roundData = {};
local conns = {};
local chamsMap = {};
local espPool = {};
local gunCham = nil;
local gunDrawLabel = nil;
local coinEspFolder = nil;
local coinGuiPool = {};
local lastCoinEspAt = 0;
local savedLighting = nil;
local customCC = nil;
local savedFov = nil;
local savedPartsCollide = {};
local savedOtherCollide = {};
local selfCharCached = nil;
local selfBaseParts = {};
local selfDescAddConn = nil;
local selfDescRemConn = nil;
local otherCollideParts = {};
local lastOtherPartsScanAt = 0;
local xrayParts = {};
local xrayMap = nil;
local xrayGen = 0;
local xrayDescConn = nil;
local cachedMap = nil;
local cachedCoinContainer = nil;
local lastMapScanAt = 0;
local lastDeepCoinScanAt = 0;
local cachedGunDrop = nil;
local lastGunScanAt = 0;
local farmCoinCooldown = {};
local flyBV = nil;
local flyBG = nil;
local farmBusy = false;
local activeTween = nil;
local origGetMouseTargetCFrame = nil;
local origGetTargetPosition = nil;
local function trackConn(c)
	if c then
		table.insert(conns, c);
	end
	return c;
end
local function setStatus(modObj, txt)
	if (modObj and modObj['StatusLabel'] and not State['Unloaded']) then
		restoreCap();
		modObj['StatusLabel']['Text'] = txt;
	end
end
local function setBtnText(btn, txt)
	if (btn and not State['Unloaded']) then
		restoreCap();
		btn['Text'] = txt;
	end
end
local function wireCycleLabel(modObj, defaultText)
	local found = nil;
	for _, r in ipairs(modObj['Body']:GetChildren()) do
		if r:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\226\61\32\41\10", "\111\164\79\65\68")) then
			for _, d in ipairs(r:GetDescendants()) do
				if (d:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\242\220\155\202\12\255\210\205\140\208", "\138\166\185\227\190\78")) and (d['Text'] == defaultText)) then
					found = d;
				end
			end
		end
	end
	return found;
end
local function syncRoundData(forceInvoke)
	if (CurrentRoundClient and (type(CurrentRoundClient.PlayerData) == LUAOBFUSACTOR_DECRYPT_STR_0("\223\117\199\59\87", "\121\171\20\165\87\50\67")) and (next(CurrentRoundClient.PlayerData) ~= nil) and not forceInvoke) then
		roundData = CurrentRoundClient['PlayerData'];
		return;
	end
	if (GetCurrentPlayerData and GetCurrentPlayerData:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\244\61\180\57\173\7\224\45\183\53\173\11\201\54", "\98\166\88\217\86\217"))) then
		local ok, data = pcall(GetCurrentPlayerData.InvokeServer, GetCurrentPlayerData);
		if (ok and (type(data) == LUAOBFUSACTOR_DECRYPT_STR_0("\226\247\123\13\131", "\188\150\150\25\97\230"))) then
			roundData = data;
		end
	end
end
if (CurrentRoundClient and CurrentRoundClient['PlayerDataChanged']) then
	trackConn(CurrentRoundClient['PlayerDataChanged']['Event']:Connect(function()
		if (CurrentRoundClient and (type(CurrentRoundClient.PlayerData) == LUAOBFUSACTOR_DECRYPT_STR_0("\206\136\93\14\9", "\141\186\233\63\98\108"))) then
			roundData = CurrentRoundClient['PlayerData'];
		end
	end));
elseif PlayerDataChanged then
	trackConn(PlayerDataChanged['OnClientEvent']:Connect(function(pData)
		if (type(pData) == LUAOBFUSACTOR_DECRYPT_STR_0("\229\235\46\186\32", "\69\145\138\76\214")) then
			roundData = pData;
		end
	end));
end
if CoinsStartedRemote then
	trackConn(CoinsStartedRemote['OnClientEvent']:Connect(function()
		State['CoinsThisRound'] = 0;
		State['DidResetThisRound'] = false;
	end));
end
if CoinCollectedRemote then
	trackConn(CoinCollectedRemote['OnClientEvent']:Connect(function(_, current, maxCap)
		if (type(current) == LUAOBFUSACTOR_DECRYPT_STR_0("\126\218\132\139\186\4", "\118\16\175\233\233\223")) then
			State['CoinsThisRound'] = current;
		end
		if ((type(maxCap) == LUAOBFUSACTOR_DECRYPT_STR_0("\133\145\56\185\235\153", "\29\235\228\85\219\142\235")) and (maxCap > 0)) then
			State['CoinsMaxRound'] = maxCap;
		end
	end));
end
local function hasToolNamed(plr, toolName)
	if not plr then
		return false;
	end
	local bp = plr:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\31\213\185\214\103\79\36\89", "\50\93\180\218\189\23\46\71"));
	if (bp and bp:FindFirstChild(toolName)) then
		return true;
	end
	local ch = plr['Character'];
	if (ch and ch:FindFirstChild(toolName)) then
		return true;
	end
	return false;
end
local function getPlayerRole(plr)
	if not plr then
		return LUAOBFUSACTOR_DECRYPT_STR_0("\247\170\85\67\71\217\70\202", "\40\190\196\59\44\36\188"), false;
	end
	local entry = roundData[plr['Name']];
	local dead = (entry and ((entry['Dead'] == true) or (entry['Killed'] == true))) or false;
	local ch = plr['Character'];
	local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\20\80\209\181\244\114\4\56", "\109\92\37\188\212\154\29"));
	if (hum and (hum['Health'] <= 0)) then
		dead = true;
	end
	if hasToolNamed(plr, LUAOBFUSACTOR_DECRYPT_STR_0("\47\225\173\197\52", "\58\100\143\196\163\81")) then
		return LUAOBFUSACTOR_DECRYPT_STR_0("\55\87\49\167\58\91\224\28", "\110\122\34\67\195\95\41\133"), dead;
	elseif hasToolNamed(plr, LUAOBFUSACTOR_DECRYPT_STR_0("\82\164\85", "\182\21\209\59\42")) then
		local r = entry and entry['Role'];
		return (((r == LUAOBFUSACTOR_DECRYPT_STR_0("\132\95\192\15\40\184\177", "\222\215\55\165\125\65")) or (r == LUAOBFUSACTOR_DECRYPT_STR_0("\4\212\212\21", "\42\76\177\166\122\146\161\141"))) and r) or LUAOBFUSACTOR_DECRYPT_STR_0("\141\143\23\193", "\22\197\234\101\174\25"), dead;
	end
	if (entry and (type(entry.Role) == LUAOBFUSACTOR_DECRYPT_STR_0("\62\32\183\213\120\168", "\230\77\84\197\188\22\207\183"))) then
		return entry['Role'], dead;
	end
	return LUAOBFUSACTOR_DECRYPT_STR_0("\208\26\200\243\143\164\254\33", "\85\153\116\166\156\236\193\144"), dead;
end
local function isPlayerAliveInRound(plr)
	if not plr then
		return false;
	end
	local ch = plr['Character'];
	local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\140\245\64\178\234\15\173\228", "\96\196\128\45\211\132"));
	local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\29\152\118\94\220\160\189\220\7\130\116\75\226\174\166\204", "\184\85\237\27\63\178\207\212"));
	if not (hum and (hum['Health'] > 0) and hrp) then
		return false;
	end
	local entry = roundData[plr['Name']];
	if entry then
		if ((entry['Dead'] == true) or (entry['Killed'] == true)) then
			return false;
		end
		return true;
	end
	return hrp['CollisionGroup'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\36\86\11\93\17\122\1\94\26\88\10\75\13\75\26", "\63\104\57\105");
end
local function findRolePlayer(roleWanted)
	for _, plr in ipairs(Players:GetPlayers()) do
		if (plr ~= LocalPlayer) then
			local role, dead = getPlayerRole(plr);
			if not dead then
				if ((role == roleWanted) or ((roleWanted == LUAOBFUSACTOR_DECRYPT_STR_0("\56\143\161\86\2\129\162", "\36\107\231\196")) and (role == LUAOBFUSACTOR_DECRYPT_STR_0("\117\176\176\136", "\231\61\213\194")))) then
					return plr;
				end
			end
		end
	end
	return nil;
end
local function refreshMapCache(forceNow)
	local now = os.clock();
	if (cachedMap and not cachedMap['Parent']) then
		cachedMap = nil;
	end
	if (cachedCoinContainer and not cachedCoinContainer['Parent']) then
		cachedCoinContainer = nil;
	end
	if (not forceNow and ((now - lastMapScanAt) < 0.75)) then
		return cachedMap, cachedCoinContainer;
	end
	lastMapScanAt = now;
	local foundMap = nil;
	local foundCC = nil;
	for _, child in ipairs(Workspace:GetChildren()) do
		if ((child:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\36\162\57\118\5", "\19\105\205\93")) or child:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\143\7\210\133\58\187", "\95\201\104\190\225"))) and (child['Name'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\157\206\198\219\163\202\211\226\160\201\195\215", "\174\207\171\161")) and (child['Name'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\193\241\15\241\225", "\183\141\158\109\147\152"))) then
			local cc = child:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\15\6\239\2\15\6\232\24\45\0\232\9\62", "\108\76\105\134"));
			if (cc or child:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\216\213\176\246\192\248", "\174\139\165\209\129"))) then
				foundMap = child;
				foundCC = cc;
				if cc then
					break;
				end
			end
		end
	end
	if (not foundCC and (forceNow or ((now - lastDeepCoinScanAt) >= 1.5))) then
		lastDeepCoinScanAt = now;
		local deepCC = Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\128\188\235\207\229\12\126\108\162\186\236\196\212", "\24\195\211\130\161\166\99\16"), true);
		if deepCC then
			foundCC = deepCC;
			if (not foundMap and deepCC['Parent'] and (deepCC['Parent'] ~= Workspace)) then
				foundMap = deepCC['Parent'];
			end
		end
	end
	cachedMap = foundMap;
	cachedCoinContainer = foundCC or (foundMap and foundMap:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\101\12\224\34\112\25\72\23\232\37\93\19\84", "\118\38\99\137\76\51"))) or nil;
	return cachedMap, cachedCoinContainer;
end
local function findActiveMap(forceNow)
	local m = refreshMapCache(forceNow);
	return m;
end
local function getCoinContainer(forceNow)
	local _, cc = refreshMapCache(forceNow);
	return cc;
end
local function resolveCoinPart(coin)
	if (not coin or not coin['Parent']) then
		return nil;
	end
	if (coin:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\222\41\9\30\12\35\233\35\1", "\64\157\70\101\114\105")) == true) then
		return nil;
	end
	local touchPart = nil;
	if coin:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\98\169\180\230\32\65\186\179", "\112\32\200\199\131")) then
		touchPart = coin;
	elseif coin:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\1\95\88\189\207", "\66\76\48\60\216\163\203")) then
		touchPart = coin:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\153\137\112\253\96\253\33\168\144\124\225", "\68\218\230\25\147\63\174")) or coin['PrimaryPart'] or coin:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\128\43\90\66\149\162\35\93", "\214\205\74\51\44")) or coin:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\217\67\235\242\65\243\95\247\253\123", "\23\154\44\130\156")) or coin:FindFirstChildWhichIsA(LUAOBFUSACTOR_DECRYPT_STR_0("\51\167\190\171\6\18\3\178", "\115\113\198\205\206\86"));
	end
	if (not touchPart or not touchPart['Parent']) then
		return nil;
	end
	if (touchPart:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\167\88\242\86\129\84\234\95\128", "\58\228\55\158")) == true) then
		return nil;
	end
	if (touchPart['Position']['Y'] < -250) then
		return nil;
	end
	local vis = ((coin ~= touchPart) and coin:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\151\134\217\32\10\164\38\161\136\220", "\85\212\233\176\78\92\205"))) or touchPart:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\105\87\129\236\124\81\155\247\75\84", "\130\42\56\232"));
	if vis then
		if (vis:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\201\186\40\239\69\60\254\176\32", "\95\138\213\68\131\32")) == true) then
			return nil;
		end
		local visPart = (vis:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\8\41\178\70\70\43\58\181", "\22\74\72\193\35")) and vis) or vis:FindFirstChildWhichIsA(LUAOBFUSACTOR_DECRYPT_STR_0("\14\120\247\93\28\120\246\76", "\56\76\25\132"));
		if (visPart and (visPart['Transparency'] >= 0.95)) then
			return nil;
		end
	elseif (coin:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\124\192\184\35\255\95\211\191", "\175\62\161\203\70")) and (#coin:GetChildren() == 0) and (coin['Transparency'] >= 0.95)) then
		return nil;
	end
	return touchPart;
end
local function findGunDropPart(forceNow)
	if (cachedGunDrop and (not cachedGunDrop['Parent'] or not cachedGunDrop:IsDescendantOf(Workspace))) then
		cachedGunDrop = nil;
	end
	local now = os.clock();
	if (not forceNow and ((now - lastGunScanAt) < 0.5)) then
		return cachedGunDrop;
	end
	lastGunScanAt = now;
	local map = findActiveMap(false);
	local drop = (map and map:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\27\200\205\55\39\51\205", "\85\92\189\163\115"))) or Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\14\185\62\28\59\163\32", "\88\73\204\80"));
	if not drop then
		drop = Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\9\150\30\98\59\213\62", "\186\78\227\112\38\73"), true);
	end
	if not drop then
		cachedGunDrop = nil;
		return nil;
	end
	if drop:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\222\86\238\80\99\123\238\67", "\26\156\55\157\53\51")) then
		cachedGunDrop = drop;
	elseif drop:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\161\215\18\220\180", "\48\236\184\118\185\216")) then
		cachedGunDrop = drop['PrimaryPart'] or drop:FindFirstChildWhichIsA(LUAOBFUSACTOR_DECRYPT_STR_0("\199\188\68\53\255\53\247\169", "\84\133\221\55\80\175"));
	else
		cachedGunDrop = nil;
	end
	return cachedGunDrop;
end
local function hasLineOfSight(originPos, targetPos, ignoreChars)
	local params = RaycastParams.new();
	params['FilterType'] = Enum['RaycastFilterType']['Exclude'];
	local filter = {};
	if LocalPlayer['Character'] then
		table.insert(filter, LocalPlayer.Character);
	end
	if ignoreChars then
		for _, inst in ipairs(ignoreChars) do
			table.insert(filter, inst);
		end
	end
	for _, tagged in ipairs(CollectionService:GetTagged(LUAOBFUSACTOR_DECRYPT_STR_0("\138\226\37\182\200\82\141\230\55\181\211\84\175\232\49\161\207", "\60\221\135\68\198\167"))) do
		table.insert(filter, tagged);
	end
	params['FilterDescendantsInstances'] = filter;
	local dir = targetPos - originPos;
	local dist = dir['Magnitude'];
	if (dist < 1) then
		return true;
	end
	local rayDir = dir['Unit'] * dist;
	for _ = 1, 8 do
		local hit = Workspace:Raycast(originPos, rayDir, params);
		if not hit then
			return true;
		end
		local inst = hit['Instance'];
		if (not inst or (inst['Transparency'] >= 0.99) or not inst['CanCollide']) then
			table.insert(filter, inst);
			params['FilterDescendantsInstances'] = filter;
		else
			return false;
		end
	end
	return false;
end
local function getEquippedOrEquip(toolName)
	local ch = LocalPlayer['Character'];
	local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\198\168\245\130\76\214\231\185", "\185\142\221\152\227\34"));
	if not (ch and hum and (hum['Health'] > 0)) then
		return nil;
	end
	local tool = ch:FindFirstChild(toolName);
	if (tool and tool:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\108\202\88\246", "\151\56\165\55\154\35\83"))) then
		return tool;
	end
	local bp = LocalPlayer:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\130\66\6\229\176\66\6\229", "\142\192\35\101"));
	local bpTool = bp and bp:FindFirstChild(toolName);
	if (bpTool and bpTool:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\226\122\38\175", "\118\182\21\73\195\135\236\204"))) then
		hum:EquipTool(bpTool);
		task.wait(0.06);
		return ch:FindFirstChild(toolName);
	end
	return nil;
end
local function shootMurderer(requireLOS)
	local murd = findRolePlayer(LUAOBFUSACTOR_DECRYPT_STR_0("\37\41\8\68\1\31\248\26", "\157\104\92\122\32\100\109"));
	if not (murd and murd['Character']) then
		return false;
	end
	local targetPart = murd['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\150\182\223\207\47\19\130\185\176\169", "\203\195\198\175\170\93\71\237")) or murd['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\6\94\51\212\95\30\245\42\121\49\218\69\33\253\60\95", "\156\78\43\94\181\49\113")) or murd['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\90\237\197\167", "\25\18\136\164\195\107\35"));
	if not targetPart then
		return false;
	end
	local ch = LocalPlayer['Character'];
	local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\192\56\164\78\124\179\200\188\218\34\166\91\66\189\211\172", "\216\136\77\201\47\18\220\161"));
	if not hrp then
		return false;
	end
	local gun = getEquippedOrEquip(LUAOBFUSACTOR_DECRYPT_STR_0("\10\249\37", "\226\77\140\75\186\104\188"));
	if not gun then
		return false;
	end
	local shootRemote = gun:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\138\198\223\48\91", "\47\217\174\176\95"));
	if (not shootRemote or not shootRemote:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\138\216\123\13\166\81\93\48\189\211\98", "\70\216\189\22\98\210\52\24"))) then
		return false;
	end
	local attach = hrp:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\253\202\173\181\210\195\220\162\148\199\251\203\183\134\208\210\210\166\137\199", "\179\186\191\195\231"));
	local originCF = (attach and attach['WorldCFrame']) or hrp['CFrame'];
	local vel = targetPart['AssemblyLinearVelocity'] or Vector3['zero'];
	local predPos = targetPart['Position'] + (vel * (State['PredictMs'] / 1000));
	if (requireLOS and not hasLineOfSight(originCF.Position, predPos, {murd['Character']})) then
		return false;
	end
	shootRemote:FireServer(originCF, CFrame.new(predPos));
	State['LastGunShotAt'] = os.clock();
	return true;
end
local function grabDroppedGun()
	if not isPlayerAliveInRound(LocalPlayer) then
		return false;
	end
	if (hasToolNamed(LocalPlayer, LUAOBFUSACTOR_DECRYPT_STR_0("\222\42\22", "\132\153\95\120")) or hasToolNamed(LocalPlayer, LUAOBFUSACTOR_DECRYPT_STR_0("\154\188\7\43\242", "\192\209\210\110\77\151\186"))) then
		return false;
	end
	local drop = findGunDropPart();
	local ch = LocalPlayer['Character'];
	local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\200\22\47\232\241\203\233\7\16\230\240\208\208\2\48\253", "\164\128\99\66\137\159"));
	if not (drop and hrp) then
		return false;
	end
	if (type(firetouchinterest) == LUAOBFUSACTOR_DECRYPT_STR_0("\6\156\231\189\20\128\230\176", "\222\96\233\137")) then
		pcall(firetouchinterest, hrp, drop, 0);
		task.wait(0.05);
		pcall(firetouchinterest, hrp, drop, 1);
		if hasToolNamed(LocalPlayer, LUAOBFUSACTOR_DECRYPT_STR_0("\158\166\169", "\144\217\211\199\127\232\147")) then
			return true;
		end
	end
	local origCF = hrp['CFrame'];
	hrp['CFrame'] = drop['CFrame'] + Vector3.new(0, 2, 0);
	task.wait(0.14);
	if hrp['Parent'] then
		hrp['CFrame'] = origCF;
	end
	return hasToolNamed(LocalPlayer, LUAOBFUSACTOR_DECRYPT_STR_0("\223\58\48", "\36\152\79\94\72\181\37\98"));
end
local function getOtherPlayerNames()
	local names = {};
	for _, plr in ipairs(Players:GetPlayers()) do
		if (plr ~= LocalPlayer) then
			table.insert(names, plr.Name);
		end
	end
	table.sort(names);
	if (#names == 0) then
		names[1] = LUAOBFUSACTOR_DECRYPT_STR_0("\159\246\72\127\216\204\79\58\197\152\87\51\214\193\66\45\196\145", "\95\183\184\39");
	end
	return names;
end
local function findPlayerByName(name)
	if ((type(name) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\166\43\245\47\90\135", "\98\213\95\135\70\52\224")) or (name == "")) then
		return nil;
	end
	local exact = Players:FindFirstChild(name);
	if (exact and exact:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\206\175\200\110\81\236", "\52\158\195\169\23")) and (exact ~= LocalPlayer)) then
		return exact;
	end
	local low = name:lower();
	for _, plr in ipairs(Players:GetPlayers()) do
		if ((plr ~= LocalPlayer) and ((plr['Name']:lower() == low) or (plr['DisplayName'] and (plr['DisplayName']:lower() == low)))) then
			return plr;
		end
	end
	return nil;
end
local function tpToPlayer(targetPlr)
	if not (targetPlr and targetPlr['Character']) then
		return false;
	end
	local tRoot = targetPlr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\82\169\63\117\136\58\114\143\72\179\61\96\182\52\105\159", "\235\26\220\82\20\230\85\27"));
	local ch = LocalPlayer['Character'];
	local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\160\180\228\195\122\135\168\237\240\123\135\181\217\195\102\156", "\20\232\193\137\162"));
	if not (tRoot and hrp) then
		return false;
	end
	hrp['AssemblyLinearVelocity'] = Vector3['zero'];
	hrp['CFrame'] = tRoot['CFrame'] * CFrame.new(0, 2, 2.5);
	return true;
end
local function flingPlayer(targetPlr, durationSec)
	if not (targetPlr and (targetPlr ~= LocalPlayer) and targetPlr['Character']) then
		return false;
	end
	local tRoot = targetPlr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\10\202\200\167\233\131\30\117\16\208\202\178\215\141\5\101", "\17\66\191\165\198\135\236\119"));
	local tHum = targetPlr['Character']:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\39\186\163\18\241\231\229\213", "\177\111\207\206\115\159\136\140"));
	local ch = LocalPlayer['Character'];
	local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\45\156\29\21\218\64\86\1\187\31\27\192\127\94\23\157", "\63\101\233\112\116\180\47"));
	local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\235\46\224\19\246\57\202\63", "\86\163\91\141\114\152"));
	if (not (tRoot and hrp and hum) or (tHum and (tHum['Health'] <= 0))) then
		return false;
	end
	if State['FlingActive'] then
		State['FlingAbort'] = true;
		local w0 = os.clock();
		while State['FlingActive'] and ((os.clock() - w0) < 0.3) do
			task.wait();
		end
	end
	State['FlingAbort'] = false;
	State['FlingActive'] = true;
	local origCF = hrp['CFrame'];
	local oldFallen = Workspace['FallenPartsDestroyHeight'];
	pcall(function()
		Workspace['FallenPartsDestroyHeight'] = NaN;
	end);
	local hadFalling = hum:GetStateEnabled(Enum['HumanoidStateType'].FallingDown);
	local hadRagdoll = hum:GetStateEnabled(Enum['HumanoidStateType'].Ragdoll);
	pcall(function()
		hum:SetStateEnabled(Enum['HumanoidStateType'].FallingDown, false);
		hum:SetStateEnabled(Enum['HumanoidStateType'].Ragdoll, false);
		hum['Sit'] = false;
	end);
	for p in pairs(savedOtherCollide) do
		if (p and p['Parent']) then
			p['CanCollide'] = true;
		end
	end
	table.clear(savedOtherCollide);
	local savedPartState = {};
	for _, p in ipairs(ch:GetDescendants()) do
		if p:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\113\10\103\118\10\82\25\96", "\90\51\107\20\19")) then
			savedPartState[p] = {p['CollisionGroup'],p['CanCollide']};
			p['CollisionGroup'] = LUAOBFUSACTOR_DECRYPT_STR_0("\169\245\131\238\40\129\228", "\93\237\144\229\143");
			if ((p['Name'] == LUAOBFUSACTOR_DECRYPT_STR_0("\61\227\253\24\5\73\28\242\194\22\4\82\37\247\226\13", "\38\117\150\144\121\107")) or (p['Name'] == LUAOBFUSACTOR_DECRYPT_STR_0("\24\171\254\63\63\143\225\40\62\180", "\90\77\219\142")) or (p['Name'] == LUAOBFUSACTOR_DECRYPT_STR_0("\202\11\54\60\94\51\117\244\23\46", "\26\134\100\65\89\44\103")) or (p['Name'] == LUAOBFUSACTOR_DECRYPT_STR_0("\197\236\34\48\171", "\196\145\131\80\67")) or (p['Name'] == LUAOBFUSACTOR_DECRYPT_STR_0("\54\181\7\12", "\136\126\208\102\104\120"))) then
				p['CanCollide'] = true;
			end
		end
	end
	local bv = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\90\133\202\90\153\87\49\94\123\131\218\90", "\49\24\234\174\35\207\50\93"));
	bv['MaxForce'] = Vector3.new(1000000000, 1000000000, 1000000000);
	bv['Velocity'] = Vector3['zero'];
	bv['Parent'] = hrp;
	local thrust = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\46\253\249\145\69\4\224\232\155\101", "\17\108\146\157\232"));
	thrust['Force'] = Vector3.new(99999, 99999, 99999);
	thrust['Location'] = Vector3.new(0, 0, 5);
	thrust['Parent'] = hrp;
	local bav = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\105\204\16\244\14\166\76\214\24\236\61\158\78\207\27\238\38\188\82", "\200\43\163\116\141\79"));
	bav['MaxTorque'] = Vector3.new(math.huge, math.huge, math.huge);
	bav['AngularVelocity'] = Vector3.new(0, 99999, 0);
	bav['P'] = math['huge'];
	bav['Parent'] = hrp;
	local pStart = tRoot['Position'];
	local flingSuccess = false;
	local dur = tonumber(durationSec) or tonumber(State.FlingDuration) or 3;
	local t0 = os.clock();
	while ((os.clock() - t0) < dur) and not State['Unloaded'] and not State['FlingAbort'] do
		if not (tRoot['Parent'] and hrp['Parent'] and ch['Parent']) then
			break;
		end
		if (tHum and (tHum['Health'] <= 0)) then
			break;
		end
		local curPos = tRoot['Position'];
		local disp = (curPos - pStart)['Magnitude'];
		local tVel = tRoot['AssemblyLinearVelocity'] or Vector3['zero'];
		if ((curPos['Y'] < -300) or (disp > 220) or (tVel['Magnitude'] > 180)) then
			flingSuccess = true;
			if ((os.clock() - t0) > 0.35) then
				break;
			end
		end
		local clampVel = ((tVel['Magnitude'] > 80) and (tVel['Unit'] * 80)) or tVel;
		local dest = curPos + (clampVel * 0.05) + Vector3.new(0, math.sin(os.clock() * 40) * 0.6, 0);
		hrp['CFrame'] = CFrame.new(dest) * (hrp['CFrame'] - hrp['CFrame']['Position']);
		hrp['AssemblyAngularVelocity'] = Vector3.new(9999, 99999, 9999);
		hrp['AssemblyLinearVelocity'] = Vector3.new(9999, 9999, 9999);
		RunService['Heartbeat']:Wait();
	end
	pcall(function()
		thrust:Destroy();
	end);
	pcall(function()
		bav:Destroy();
	end);
	pcall(function()
		bv:Destroy();
	end);
	pcall(function()
		Workspace['FallenPartsDestroyHeight'] = oldFallen;
	end);
	for part, st in pairs(savedPartState) do
		if (part and part['Parent']) then
			pcall(function()
				part['CollisionGroup'] = st[1];
				part['CanCollide'] = st[2];
			end);
		end
	end
	pcall(function()
		hum:SetStateEnabled(Enum['HumanoidStateType'].FallingDown, hadFalling);
		hum:SetStateEnabled(Enum['HumanoidStateType'].Ragdoll, hadRagdoll);
	end);
	if hrp['Parent'] then
		hrp['AssemblyAngularVelocity'] = Vector3['zero'];
		hrp['AssemblyLinearVelocity'] = Vector3['zero'];
		hrp['CFrame'] = origCF;
		task.defer(function()
			if (hrp and hrp['Parent']) then
				hrp['AssemblyAngularVelocity'] = Vector3['zero'];
				hrp['AssemblyLinearVelocity'] = Vector3['zero'];
				hrp['CFrame'] = origCF;
			end
		end);
	end
	State['FlingActive'] = false;
	return flingSuccess;
end
local function flingAllPlayers()
	if State['FlingAllActive'] then
		State['FlingAllActive'] = false;
		State['FlingAbort'] = true;
		return;
	end
	State['FlingAllActive'] = true;
	local list = Players:GetPlayers();
	for _, plr in ipairs(list) do
		if (State['Unloaded'] or not State['FlingAllActive']) then
			break;
		end
		if ((plr ~= LocalPlayer) and plr['Character'] and plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\151\35\48\130\190\251\234\187\4\50\140\164\196\226\173\34", "\131\223\86\93\227\208\148"))) then
			flingPlayer(plr, math.min(1.6, State['FlingDuration'] or 3));
			task.wait(0.15);
		end
	end
	State['FlingAllActive'] = false;
end
local function getSilentTargetCFrame()
	if State['Unloaded'] then
		return nil;
	end
	local cam = Workspace['CurrentCamera'];
	local ch = LocalPlayer['Character'];
	local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\203\80\187\183\19\186\234\65\132\185\18\161\211\68\164\162", "\213\131\37\214\214\125"));
	if not (cam and hrp) then
		return nil;
	end
	if (math.random(1, 100) > (tonumber(State.SilentHitChance) or 100)) then
		return nil;
	end
	local myRole = getPlayerRole(LocalPlayer);
	local targets = {};
	if (myRole == LUAOBFUSACTOR_DECRYPT_STR_0("\11\62\55\187\228\52\46\55", "\129\70\75\69\223")) then
		for _, plr in ipairs(Players:GetPlayers()) do
			if ((plr ~= LocalPlayer) and isPlayerAliveInRound(plr)) then
				table.insert(targets, plr);
			end
		end
	else
		local murd = findRolePlayer(LUAOBFUSACTOR_DECRYPT_STR_0("\107\222\225\237\121\253\67\217", "\143\38\171\147\137\28"));
		if (murd and isPlayerAliveInRound(murd)) then
			table.insert(targets, murd);
		end
	end
	local partName = TARGET_PARTS[State['SilentTargetPartIdx']] or LUAOBFUSACTOR_DECRYPT_STR_0("\229\146\169\246\17\215\219\194\145\182", "\180\176\226\217\147\99\131");
	local vpCenter = cam['ViewportSize'] * 0.5;
	local originAttach = hrp:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\244\172\33\53\210\160\44\6\192\173\14\19\199\184\44\15\222\188\33\19", "\103\179\217\79"));
	local originPos = (originAttach and originAttach['WorldPosition']) or hrp['Position'];
	local bestCF, bestScore, bestName = nil, math['huge'], nil;
	for _, plr in ipairs(targets) do
		local pCh = plr['Character'];
		local tp = pCh and (pCh:FindFirstChild(partName) or pCh:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\127\167\12\208\83\184\172\88\164\19", "\195\42\215\124\181\33\236")) or pCh:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\37\76\58\63\43\247\4\93\5\49\42\236\61\88\37\42", "\152\109\57\87\94\69")) or pCh:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\209\210\11\167", "\200\153\183\106\195\222\178\52")));
		if (tp and tp:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\16\226\155\56\121\91\32\247", "\58\82\131\232\93\41"))) then
			local predPos = tp['Position'] + ((tp['AssemblyLinearVelocity'] or Vector3['zero']) * (State['PredictMs'] / 1000));
			local okFov = State['SilentIgnoreFOV'];
			local score = (predPos - originPos)['Magnitude'];
			if not okFov then
				local sp, onScr = cam:WorldToViewportPoint(predPos);
				if (onScr and (sp['Z'] > 0)) then
					local d2 = (Vector2.new(sp.X, sp.Y) - vpCenter)['Magnitude'];
					if (d2 <= State['SilentAimFOV']) then
						okFov = true;
						score = d2;
					end
				end
			end
			if okFov then
				local okLos = not State['SilentVisCheck'] or hasLineOfSight(originPos, predPos, {pCh});
				if (okLos and (score < bestScore)) then
					bestScore = score;
					bestCF = CFrame.new(predPos);
					bestName = plr['Name'];
				end
			end
		end
	end
	if (bestCF and bestName) then
		State['SilentShotsRedirected'] = State['SilentShotsRedirected'] + 1;
		State['SilentLastTarget'] = bestName;
	end
	return bestCF;
end
if WeaponServiceMod then
	local origStore = (genv and genv['_CiemnyMM2OrigWS']) or {};
	if genv then
		genv['_CiemnyMM2OrigWS'] = origStore;
	end
	if (type(WeaponServiceMod.GetMouseTargetCFrame) == LUAOBFUSACTOR_DECRYPT_STR_0("\133\66\222\22\73\54\140\89", "\95\227\55\176\117\61")) then
		origStore['GetMouseTargetCFrame'] = origStore['GetMouseTargetCFrame'] or WeaponServiceMod['GetMouseTargetCFrame'];
		origGetMouseTargetCFrame = origStore['GetMouseTargetCFrame'];
		WeaponServiceMod.GetMouseTargetCFrame = function(self, ...)
			if (not State['Unloaded'] and (State['SilentAimEnabled'] or (State['SilentThrowAim'] and hasToolNamed(LocalPlayer, LUAOBFUSACTOR_DECRYPT_STR_0("\51\112\42\77\174", "\203\120\30\67\43"))))) then
				local ok, silentCF = pcall(getSilentTargetCFrame);
				if (ok and (typeof(silentCF) == LUAOBFUSACTOR_DECRYPT_STR_0("\210\3\95\238\212\244", "\185\145\69\45\143"))) then
					return silentCF;
				end
			end
			return origGetMouseTargetCFrame(self, ...);
		end;
	end
	if (type(WeaponServiceMod.GetTargetPosition) == LUAOBFUSACTOR_DECRYPT_STR_0("\140\10\23\165\200\131\16\23", "\188\234\127\121\198")) then
		origStore['GetTargetPosition'] = origStore['GetTargetPosition'] or WeaponServiceMod['GetTargetPosition'];
		origGetTargetPosition = origStore['GetTargetPosition'];
		WeaponServiceMod.GetTargetPosition = function(self, x, y, ...)
			if (not State['Unloaded'] and (State['SilentAimEnabled'] or (State['SilentThrowAim'] and hasToolNamed(LocalPlayer, LUAOBFUSACTOR_DECRYPT_STR_0("\19\60\26\133\61", "\227\88\82\115"))))) then
				local ok, silentCF = pcall(getSilentTargetCFrame);
				if (ok and (typeof(silentCF) == LUAOBFUSACTOR_DECRYPT_STR_0("\96\57\168\166\15\118", "\19\35\127\218\199\98"))) then
					return silentCF;
				end
			end
			return origGetTargetPosition(self, x, y, ...);
		end;
	end
end
local function xrayOnePart(inst)
	if (inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\62\250\25\231\44\250\24\246", "\130\124\155\106")) and (inst['Transparency'] < 0.5) and (xrayParts[inst] == nil)) then
		xrayParts[inst] = inst['LocalTransparencyModifier'];
		inst['LocalTransparencyModifier'] = 0.65;
	end
end
local function applyXRay(targetMap)
	local map = targetMap or findActiveMap(true);
	if (map and (map == xrayMap)) then
		return;
	end
	if xrayDescConn then
		pcall(function()
			xrayDescConn:Disconnect();
		end);
		xrayDescConn = nil;
	end
	if not map then
		xrayMap = nil;
		return;
	end
	xrayGen = xrayGen + 1;
	local myGen = xrayGen;
	xrayMap = map;
	xrayDescConn = map['DescendantAdded']:Connect(function(inst)
		if (State['XRayEnabled'] and not State['Unloaded'] and (xrayMap == map)) then
			xrayOnePart(inst);
		end
	end);
	task.spawn(function()
		local list = map:GetDescendants();
		local stepCount = 0;
		for i = 1, #list do
			if ((myGen ~= xrayGen) or not State['XRayEnabled'] or State['Unloaded'] or not map['Parent']) then
				return;
			end
			xrayOnePart(list[i]);
			stepCount = stepCount + 1;
			if (stepCount >= 350) then
				stepCount = 0;
				task.wait();
			end
		end
	end);
end
local function restoreXRay(syncNow)
	xrayGen = xrayGen + 1;
	local myGen = xrayGen;
	xrayMap = nil;
	if xrayDescConn then
		pcall(function()
			xrayDescConn:Disconnect();
		end);
		xrayDescConn = nil;
	end
	if syncNow then
		for inst, origMod in pairs(xrayParts) do
			if (inst and inst['Parent']) then
				pcall(function()
					inst['LocalTransparencyModifier'] = origMod;
				end);
			end
			xrayParts[inst] = nil;
		end
		return;
	end
	local toRestore = {};
	for inst, origMod in pairs(xrayParts) do
		toRestore[#toRestore + 1] = {inst,origMod};
		xrayParts[inst] = nil;
	end
	task.spawn(function()
		local stepCount = 0;
		for i = 1, #toRestore do
			if ((myGen ~= xrayGen) or State['XRayEnabled']) then
				return;
			end
			local item = toRestore[i];
			local inst = item[1];
			if (inst and inst['Parent']) then
				pcall(function()
					inst['LocalTransparencyModifier'] = item[2];
				end);
			end
			stepCount = stepCount + 1;
			if (stepCount >= 400) then
				stepCount = 0;
				task.wait();
			end
		end
	end);
end
local function stopFly()
	if flyBV then
		pcall(function()
			flyBV:Destroy();
		end);
		flyBV = nil;
	end
	if flyBG then
		pcall(function()
			flyBG:Destroy();
		end);
		flyBG = nil;
	end
	local ch = LocalPlayer['Character'];
	local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\253\222\251\174\173\249\117\187", "\223\181\171\150\207\195\150\28"));
	if hum then
		hum['PlatformStand'] = false;
	end
end
local function spectateRole(roleWanted)
	local cam = Workspace['CurrentCamera'];
	if not cam then
		return false;
	end
	if not roleWanted then
		local hum = LocalPlayer['Character'] and LocalPlayer['Character']:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\100\47\238\175\7\67\51\231", "\105\44\90\131\206"));
		if hum then
			cam['CameraSubject'] = hum;
		end
		return true;
	end
	local plr = findRolePlayer(roleWanted);
	local hum = plr and plr['Character'] and plr['Character']:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\215\245\191\184\6\49\246\228", "\94\159\128\210\217\104"));
	if hum then
		cam['CameraSubject'] = hum;
		return true;
	end
	return false;
end
local function newDraw(kind, props)
	if not HAS_DRAWING then
		return nil;
	end
	local ok, d = pcall(Drawing.new, kind);
	if (not ok or not d) then
		return nil;
	end
	if props then
		for k, v in pairs(props) do
			pcall(function()
				d[k] = v;
			end);
		end
	end
	return d;
end
local fovOuter = newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\115\240\20\188\83\122", "\26\48\153\102\223\63\31\153"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\44\85\224\192\11\68\232\224", "\147\98\32\141")]=72,[LUAOBFUSACTOR_DECRYPT_STR_0("\44\75\234\201\13\88\78\11\80", "\43\120\35\131\170\102\54")]=3.2,[LUAOBFUSACTOR_DECRYPT_STR_0("\119\9\139\185\183", "\228\52\102\231\214\197\208")]=Color3.fromRGB(10, 10, 18),[LUAOBFUSACTOR_DECRYPT_STR_0("\42\242\116\196\249\155\24\196\27\238\118\211", "\182\126\128\21\170\138\235\121")]=0.72,[LUAOBFUSACTOR_DECRYPT_STR_0("\173\211\57\234\131\23", "\102\235\186\85\134\230\115\80")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\97\5\45\86\112\216\39", "\66\55\108\94\63\18\180")]=false});
local fovInner = newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\55\132\151\52\43\92", "\57\116\237\229\87\71"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\132\164\224\212\126\234\66\185", "\39\202\209\141\135\23\142")]=72,[LUAOBFUSACTOR_DECRYPT_STR_0("\203\59\0\9\57\246\250\32\26", "\152\159\83\105\106\82")]=1.6,[LUAOBFUSACTOR_DECRYPT_STR_0("\162\201\93\253\219", "\60\225\166\49\146\169")]=Color3.fromRGB(175, 115, 255),[LUAOBFUSACTOR_DECRYPT_STR_0("\27\12\46\36\18\23\46\12\42\36\2\30", "\103\79\126\79\74\97")]=0.95,[LUAOBFUSACTOR_DECRYPT_STR_0("\156\118\223\127\91\30", "\122\218\31\179\19\62")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\133\223\222\200\203\173\64", "\37\211\182\173\161\169\193")]=false});
local silentFovOuter = newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\212\51\95\218\36\126", "\217\151\90\45\185\72\27"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\237\105\234\33\95\199\121\244", "\54\163\28\135\114")]=72,[LUAOBFUSACTOR_DECRYPT_STR_0("\28\211\84\129\69\113\45\200\78", "\31\72\187\61\226\46")]=3.2,[LUAOBFUSACTOR_DECRYPT_STR_0("\224\9\79\221\85", "\68\163\102\35\178\39\30")]=Color3.fromRGB(10, 10, 18),[LUAOBFUSACTOR_DECRYPT_STR_0("\138\98\219\201\16\165\130\3\187\126\217\222", "\113\222\16\186\167\99\213\227")]=0.72,[LUAOBFUSACTOR_DECRYPT_STR_0("\8\7\247\250\43\10", "\150\78\110\155")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\179\204\52\232\166\18\186", "\32\229\165\71\129\196\126\223")]=false});
local silentFovInner = newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\224\128\214\130\141\208", "\181\163\233\164\225\225"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\126\158\51\68\89\143\59\100", "\23\48\235\94")]=72,[LUAOBFUSACTOR_DECRYPT_STR_0("\72\210\209\94\92\61\215\111\201", "\178\28\186\184\61\55\83")]=1.6,[LUAOBFUSACTOR_DECRYPT_STR_0("\231\194\75\51\224", "\149\164\173\39\92\146\110")]=Color3.fromRGB(255, 155, 105),[LUAOBFUSACTOR_DECRYPT_STR_0("\199\53\17\17\9\11\242\53\21\17\25\2", "\123\147\71\112\127\122")]=0.95,[LUAOBFUSACTOR_DECRYPT_STR_0("\234\196\142\125\67\200", "\38\172\173\226\17")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\123\24\63\230\79\29\41", "\143\45\113\76")]=false});
gunDrawLabel = newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\140\189\4\40", "\92\216\216\124"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\104\59\182\69", "\157\59\82\204\32")]=14,[LUAOBFUSACTOR_DECRYPT_STR_0("\27\59\237\238\236\248", "\209\88\94\131\154\137\138\179")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\7\180\208\112\23\45\52", "\66\72\193\164\28\126\67\81")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\193\35\166\76", "\22\135\76\200\56\70")]=2,[LUAOBFUSACTOR_DECRYPT_STR_0("\174\63\244\43\79", "\129\237\80\152\68\61")]=Color3.fromRGB(255, 215, 70),[LUAOBFUSACTOR_DECRYPT_STR_0("\126\189\16\255\21\25\93\114\167\8\252\14", "\56\49\200\100\147\124\119")]=Color3.fromRGB(8, 8, 14),[LUAOBFUSACTOR_DECRYPT_STR_0("\250\55\172\249\206\50\186", "\144\172\94\223")]=false});
local function snapPx(v)
	return math.floor(v + 0.5);
end
local function createEspEntry()
	if not HAS_DRAWING then
		return nil;
	end
	local corners, cornerOuts = {}, {};
	for i = 1, 8 do
		cornerOuts[i] = newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\8\6\172\66", "\39\68\111\194"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\226\174\238\196\114\185\211\181\244", "\215\182\198\135\167\25")]=3.2,[LUAOBFUSACTOR_DECRYPT_STR_0("\174\70\230\71\159", "\40\237\41\138")]=Color3.fromRGB(8, 8, 14),[LUAOBFUSACTOR_DECRYPT_STR_0("\243\102\251\246\89\215\117\232\253\68\196\109", "\42\167\20\154\152")]=0.85,[LUAOBFUSACTOR_DECRYPT_STR_0("\112\215\172\70\116\57", "\65\42\158\194\34\17")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\44\46\65\5\47\225\30", "\142\122\71\50\108\77\141\123")]=false});
		corners[i] = newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\57\171\241\29", "\91\117\194\159\120"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\46\21\55\27\62\255\33\9\14", "\68\122\125\94\120\85\145")]=1.5,[LUAOBFUSACTOR_DECRYPT_STR_0("\45\53\193\90\205\193", "\218\119\124\175\62\168\185")]=2,[LUAOBFUSACTOR_DECRYPT_STR_0("\147\249\91\205\167\252\77", "\164\197\144\40")]=false});
	end
	return {[LUAOBFUSACTOR_DECRYPT_STR_0("\129\255\178\173\212\186\143", "\214\227\144\202\235\189")]=newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\222\180\146\122\2\182", "\92\141\197\231\27\112\211\51"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\192\246\134\175\212\226", "\177\134\159\234\195")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\137\249\62\174\218\173\234\45\165\199\190\242", "\169\221\139\95\192")]=0.11,[LUAOBFUSACTOR_DECRYPT_STR_0("\228\162\113\59\39\62", "\70\190\235\31\95\66")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\140\235\9\239\231\182\231", "\133\218\130\122\134")]=false}),[LUAOBFUSACTOR_DECRYPT_STR_0("\62\240\251\235\201\183", "\88\92\159\131\164\188\195")]=newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\179\63\170\74\197\238", "\189\224\78\223\43\183\139"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\26\244\131\21\202\32\249\153\5", "\161\78\156\234\118")]=3.2,[LUAOBFUSACTOR_DECRYPT_STR_0("\129\190\197\208\162\179", "\188\199\215\169")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\223\6\83\116\250", "\136\156\105\63\27")]=Color3.fromRGB(8, 8, 14),[LUAOBFUSACTOR_DECRYPT_STR_0("\47\158\120\58\8\156\120\38\30\130\122\45", "\84\123\236\25")]=0.85,[LUAOBFUSACTOR_DECRYPT_STR_0("\202\162\164\19\169\173", "\213\144\235\202\119\204")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\21\17\205\35\42\47\72", "\45\67\120\190\74\72\67")]=false}),[LUAOBFUSACTOR_DECRYPT_STR_0("\34\45\245", "\137\64\66\141\197\153\232\142")]=newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\48\193\55\167\154\6", "\232\99\176\66\198"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\216\41\33\5\112\131\252\63\255", "\76\140\65\72\102\27\237\153")]=1.4,[LUAOBFUSACTOR_DECRYPT_STR_0("\108\211\26\222\210\5", "\222\42\186\118\178\183\97")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\103\197\74\142\88\244", "\234\61\140\36")]=2,[LUAOBFUSACTOR_DECRYPT_STR_0("\23\212\169\123\13\45\216", "\111\65\189\218\18")]=false}),[LUAOBFUSACTOR_DECRYPT_STR_0("\64\68\9\59\14\78\128\86\95\8", "\207\35\43\123\85\107\60")]=cornerOuts,[LUAOBFUSACTOR_DECRYPT_STR_0("\115\165\178\228\124\98\185", "\25\16\202\192\138")]=corners,[LUAOBFUSACTOR_DECRYPT_STR_0("\243\202\160\231", "\148\157\171\205\130\201")]=newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\23\209\108\61", "\150\67\180\20\73\177"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\190\17\0\72", "\45\237\120\122")]=13,[LUAOBFUSACTOR_DECRYPT_STR_0("\244\237\172\56\210\250", "\76\183\136\194")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\85\243\241\52\89\65\17", "\116\26\134\133\88\48\47")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\56\206\174\240", "\18\126\161\192\132\221")]=2,[LUAOBFUSACTOR_DECRYPT_STR_0("\112\61\186\8\95\81\45\141\11\90\80\58", "\54\63\72\206\100")]=Color3.fromRGB(8, 8, 14),[LUAOBFUSACTOR_DECRYPT_STR_0("\242\112\75\126\224\99", "\27\168\57\37\26\133")]=4,[LUAOBFUSACTOR_DECRYPT_STR_0("\27\163\111\161\213\33\175", "\183\77\202\28\200")]=false}),[LUAOBFUSACTOR_DECRYPT_STR_0("\26\54\157\9", "\104\119\83\233")]=newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\193\253\63\54", "\35\149\152\71\66"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\42\225\88\181", "\90\121\136\34\208")]=11,[LUAOBFUSACTOR_DECRYPT_STR_0("\228\11\91\10\194\28", "\126\167\110\53")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\18\5\58\244\213\49\56", "\95\93\112\78\152\188")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\231\250\139\1", "\178\161\149\229\117\132\222")]=2,[LUAOBFUSACTOR_DECRYPT_STR_0("\167\206\201\160\168\24\163\0\135\215\210\190", "\67\232\187\189\204\193\118\198")]=Color3.fromRGB(8, 8, 14),[LUAOBFUSACTOR_DECRYPT_STR_0("\177\7\187\36\62\26", "\143\235\78\213\64\91\98")]=4,[LUAOBFUSACTOR_DECRYPT_STR_0("\187\65\151\224\114\186\136", "\214\237\40\228\137\16")]=false}),[LUAOBFUSACTOR_DECRYPT_STR_0("\132\241\253\214\20\137\144\247", "\198\229\131\143\185\99")]=newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\101\158\161\114\95\139\164\118", "\19\49\236\200"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\216\62\250\187\225\190", "\218\158\87\150\215\132")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\216\17\213\237\36", "\173\155\126\185\130\86\66")]=Color3.fromRGB(8, 8, 14),[LUAOBFUSACTOR_DECRYPT_STR_0("\209\180\187\201\155\252\228\180\191\201\139\245", "\140\133\198\218\167\232")]=0.85,[LUAOBFUSACTOR_DECRYPT_STR_0("\143\7\186\121\129\173", "\228\213\78\212\29")]=3,[LUAOBFUSACTOR_DECRYPT_STR_0("\177\69\165\12\233\139\73", "\139\231\44\214\101")]=false}),[LUAOBFUSACTOR_DECRYPT_STR_0("\216\253\20\81\7", "\118\185\143\102\62\112\209\81")]=newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\104\98\32\231\171\18\16\61", "\88\60\16\73\134\197\117\124"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\118\227\244\196\68\84", "\33\48\138\152\168")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\70\4\49\95\210\39\115\4\53\95\194\46", "\87\18\118\80\49\161")]=0.92,[LUAOBFUSACTOR_DECRYPT_STR_0("\118\55\212\164\181\84", "\208\44\126\186\192")]=4,[LUAOBFUSACTOR_DECRYPT_STR_0("\193\19\183\207\22\240\204", "\46\151\122\196\166\116\156\169")]=false})};
end
local function hideEspEntry(e)
	if not e then
		return;
	end
	for _, k in ipairs({LUAOBFUSACTOR_DECRYPT_STR_0("\231\226\94\60\242\233\225", "\155\133\141\38\122"),LUAOBFUSACTOR_DECRYPT_STR_0("\39\37\180\110\90\107", "\197\69\74\204\33\47\31"),LUAOBFUSACTOR_DECRYPT_STR_0("\242\64\66", "\231\144\47\58"),LUAOBFUSACTOR_DECRYPT_STR_0("\188\217\215\112", "\89\210\184\186\21\120\93\175"),LUAOBFUSACTOR_DECRYPT_STR_0("\188\86\104\212", "\90\209\51\28\181\25"),LUAOBFUSACTOR_DECRYPT_STR_0("\209\105\69\225\168\255\110\67", "\223\176\27\55\142"),LUAOBFUSACTOR_DECRYPT_STR_0("\37\169\220\186\51", "\213\68\219\174")}) do
		if e[k] then
			e[k]['Visible'] = false;
		end
	end
	for _, l in ipairs(e.cornerOuts) do
		if l then
			l['Visible'] = false;
		end
	end
	for _, l in ipairs(e.corners) do
		if l then
			l['Visible'] = false;
		end
	end
end
local function destroyEspEntry(e)
	if not e then
		return;
	end
	for _, k in ipairs({LUAOBFUSACTOR_DECRYPT_STR_0("\9\239\59\193\35\201\51", "\31\107\128\67\135\74\165\95"),LUAOBFUSACTOR_DECRYPT_STR_0("\218\231\228\98\84\165", "\209\184\136\156\45\33"),LUAOBFUSACTOR_DECRYPT_STR_0("\5\199\109", "\216\103\168\21\104"),LUAOBFUSACTOR_DECRYPT_STR_0("\118\172\78\161", "\196\24\205\35"),LUAOBFUSACTOR_DECRYPT_STR_0("\35\142\247\7", "\102\78\235\131"),LUAOBFUSACTOR_DECRYPT_STR_0("\251\60\38\75\80\22\162\32", "\84\154\78\84\36\39\89\215"),LUAOBFUSACTOR_DECRYPT_STR_0("\252\243\68\87\18", "\101\157\129\54\56")}) do
		if e[k] then
			pcall(function()
				e[k]:Remove();
			end);
		end
	end
	for _, l in ipairs(e.cornerOuts) do
		if l then
			pcall(function()
				l:Remove();
			end);
		end
	end
	for _, l in ipairs(e.corners) do
		if l then
			pcall(function()
				l:Remove();
			end);
		end
	end
end
local function clearAllEsp()
	for p, e in pairs(espPool) do
		destroyEspEntry(e);
		espPool[p] = nil;
	end
end
local function clearAllChams()
	for p, hl in pairs(chamsMap) do
		pcall(function()
			hl:Destroy();
		end);
		chamsMap[p] = nil;
	end
	if gunCham then
		pcall(function()
			gunCham:Destroy();
		end);
		gunCham = nil;
	end
end
local function getCoinEspFolder()
	if (coinEspFolder and coinEspFolder['Parent']) then
		return coinEspFolder;
	end
	restoreCap();
	local parent = nil;
	if (type(gethui) == LUAOBFUSACTOR_DECRYPT_STR_0("\27\188\132\168\55\112\18\167", "\25\125\201\234\203\67")) then
		local ok, h = pcall(gethui);
		if (ok and (typeof(h) == LUAOBFUSACTOR_DECRYPT_STR_0("\80\250\11\23\21\41\16\124", "\115\25\148\120\99\116\71"))) then
			parent = h;
		end
	end
	if not parent then
		local ok, cg = pcall(game.GetService, game, LUAOBFUSACTOR_DECRYPT_STR_0("\47\50\171\33\102\25\52", "\33\108\93\217\68"));
		if (ok and cg) then
			parent = cg;
		end
	end
	if (not parent and LocalPlayer) then
		parent = LocalPlayer:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\235\71\160\180\222\89\134\184\210", "\205\187\43\193"));
	end
	if not parent then
		return nil;
	end
	local existing = parent:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\193\81\12\218\243\124\28\242\211\32\38\208\247\124\32\204\238", "\191\158\18\101"));
	if existing then
		pcall(function()
			existing:Destroy();
		end);
	end
	local folder = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\227\204\139\179\170\215", "\207\165\163\231\215"));
	folder['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\249\218\240\83\41\126\223\212\212\4\7\127\207\247\220\69\52", "\16\166\153\153\54\68");
	local okP = pcall(function()
		folder['Parent'] = parent;
	end);
	if (not okP and LocalPlayer) then
		local pg = LocalPlayer:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\226\191\193\95\49\51\222\199\186", "\153\178\211\160\38\84\65"));
		if pg then
			pcall(function()
				folder['Parent'] = pg;
			end);
		end
	end
	coinEspFolder = folder;
	return coinEspFolder;
end
local function ensureCoinGuiSlot(idx)
	local slot = coinGuiPool[idx];
	if (slot and slot['gui'] and slot['gui']['Parent']) then
		return slot;
	end
	local folder = getCoinEspFolder();
	if not folder then
		return nil;
	end
	restoreCap();
	local bb = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\160\2\86\39\128\4\91\57\134\44\79\34", "\75\226\107\58"));
	bb['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\123\209\24\116\37\195\202", "\173\56\190\113\26\113\162") .. tostring(idx);
	bb['Size'] = UDim2.fromOffset(92, 22);
	bb['StudsOffset'] = Vector3.new(0, 1.1, 0);
	bb['AlwaysOnTop'] = true;
	bb['LightInfluence'] = 0;
	bb['MaxDistance'] = 800;
	bb['ResetOnSpawn'] = false;
	bb['Enabled'] = false;
	local dot = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\237\204\44\8\242", "\151\171\190\77\101"));
	dot['AnchorPoint'] = Vector2.new(0.5, 0.5);
	dot['Position'] = UDim2.new(0.5, 0, 0.85, 0);
	dot['Size'] = UDim2.fromOffset(6, 6);
	dot['BackgroundColor3'] = Color3.fromRGB(255, 215, 65);
	dot['BorderSizePixel'] = 0;
	dot['Parent'] = bb;
	local dotCorner = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\240\6\219\166\234\115\14\215", "\107\165\79\152\201\152\29"));
	dotCorner['CornerRadius'] = UDim.new(1, 0);
	dotCorner['Parent'] = dot;
	local dotStroke = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\98\103\219\223\70\112\92\75", "\31\55\46\136\171\52"));
	dotStroke['Color'] = Color3.fromRGB(10, 10, 16);
	dotStroke['Thickness'] = 1.2;
	dotStroke['Parent'] = dot;
	local lbl = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\229\45\196\224\253\41\222\241\221", "\148\177\72\188"));
	lbl['Size'] = UDim2.new(1, 0, 0, 15);
	lbl['Position'] = UDim2.fromOffset(0, 0);
	lbl['BackgroundTransparency'] = 1;
	lbl['Font'] = Enum['Font']['GothamBold'];
	lbl['TextSize'] = 11;
	lbl['TextColor3'] = Color3.fromRGB(255, 228, 105);
	lbl['TextStrokeColor3'] = Color3.fromRGB(8, 8, 14);
	lbl['TextStrokeTransparency'] = 0.15;
	lbl['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\133\185\94\221", "\179\198\214\55");
	lbl['Parent'] = bb;
	bb['Parent'] = folder;
	slot = {[LUAOBFUSACTOR_DECRYPT_STR_0("\247\25\123", "\179\144\108\18\22\37")]=bb,[LUAOBFUSACTOR_DECRYPT_STR_0("\202\161\23", "\175\166\195\123\233")]=lbl};
	coinGuiPool[idx] = slot;
	return slot;
end
local function hideCoinEsp()
	for i = 1, #coinGuiPool do
		local slot = coinGuiPool[i];
		if (slot and slot['gui']) then
			slot['gui']['Enabled'] = false;
			slot['gui']['Adornee'] = nil;
		end
	end
end
local function destroyCoinEsp()
	hideCoinEsp();
	table.clear(coinGuiPool);
	if coinEspFolder then
		pcall(function()
			coinEspFolder:Destroy();
		end);
		coinEspFolder = nil;
	end
end
local function stepCoinEsp(camPos)
	if (not State['CoinEspEnabled'] or State['Unloaded']) then
		hideCoinEsp();
		return;
	end
	local now = os.clock();
	if ((now - lastCoinEspAt) < 0.22) then
		return;
	end
	lastCoinEspAt = now;
	local cc = getCoinContainer(false);
	local near = {};
	if cc then
		local kids = cc:GetChildren();
		for i = 1, #kids do
			local part = resolveCoinPart(kids[i]);
			if part then
				near[#near + 1] = {[LUAOBFUSACTOR_DECRYPT_STR_0("\255\195\79\93", "\144\143\162\61\41")]=part,d=(part['Position'] - camPos)['Magnitude']};
			end
		end
		if (#near > 1) then
			table.sort(near, function(a, b)
				return a['d'] < b['d'];
			end);
		end
	end
	local count = math.min(20, #near);
	restoreCap();
	for i = 1, count do
		local slot = ensureCoinGuiSlot(i);
		if (slot and slot['gui']) then
			slot['gui']['Adornee'] = near[i]['part'];
			slot['lbl']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\195\220\20\94\50\188\118\228\222\32", "\83\128\179\125\48\18\231"), math.floor(near[i].d));
			slot['gui']['Enabled'] = true;
		end
	end
	for i = count + 1, #coinGuiPool do
		local slot = coinGuiPool[i];
		if (slot and slot['gui'] and slot['gui']['Enabled']) then
			slot['gui']['Enabled'] = false;
			slot['gui']['Adornee'] = nil;
		end
	end
end
local function updateVisuals(cam)
	local vp = cam['ViewportSize'];
	local vpCenter = vp * 0.5;
	local camPos = cam['CFrame']['Position'];
	if (not State['EspEnabled'] or State['Unloaded']) then
		State['EspDrawnCount'] = 0;
		for p, hl in pairs(chamsMap) do
			pcall(function()
				hl:Destroy();
			end);
			chamsMap[p] = nil;
		end
		for _, e in pairs(espPool) do
			hideEspEntry(e);
		end
	else
		local espMode = ESP_MODES[State['EspModeIdx']] or LUAOBFUSACTOR_DECRYPT_STR_0("\127\184\235\216\84\94\22\247\208\213\70\19\78", "\126\61\215\147\189\39");
		local wantChams = (espMode == LUAOBFUSACTOR_DECRYPT_STR_0("\87\241\17\92\56\220\21\68\117\236", "\37\24\159\125")) or ((espMode == LUAOBFUSACTOR_DECRYPT_STR_0("\248\169\109\71\201\230\62\2\249\174\116\79\201", "\34\186\198\21")) and State['EspChams']);
		local wantBoxes = (espMode == LUAOBFUSACTOR_DECRYPT_STR_0("\215\6\201\68\130\218\7\221\88\209", "\162\152\104\165\61")) or (espMode == LUAOBFUSACTOR_DECRYPT_STR_0("\239\32\170\120\99\165\134\111\145\117\113\232\222", "\133\173\79\210\29\16"));
		local rawBoxStyle = BOX_STYLES[State['EspBoxStyleIdx']] or LUAOBFUSACTOR_DECRYPT_STR_0("\174\115\255\37\136\110", "\75\237\28\141");
		local boxStyle = ((espMode == LUAOBFUSACTOR_DECRYPT_STR_0("\243\81\192\168\111\57\232\249\217\76", "\129\188\63\172\209\79\123\135")) and (rawBoxStyle == LUAOBFUSACTOR_DECRYPT_STR_0("\111\226\224", "\173\32\132\134")) and LUAOBFUSACTOR_DECRYPT_STR_0("\109\20\26\225\171\35", "\173\46\123\104\143\206\81")) or rawBoxStyle;
		local seen = {};
		local drawnCount = 0;
		for _, plr in ipairs(Players:GetPlayers()) do
			if (plr ~= LocalPlayer) then
				local ch = plr['Character'];
				local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\156\8\47\139\75\140\8\176\47\45\133\81\179\0\166\9", "\97\212\125\66\234\37\227"));
				local head = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\162\230\183\49", "\126\234\131\214\85"));
				local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\172\192\68\91\65\139\220\77", "\47\228\181\41\58"));
				local role, dead = getPlayerRole(plr);
				if (ch and hrp and hum and (not State['EspHideDead'] or not dead)) then
					local dist = (hrp['Position'] - camPos)['Magnitude'];
					if (dist <= State['EspMaxDist']) then
						seen[plr] = true;
						drawnCount = drawnCount + 1;
						local col = (dead and ROLE_COLORS['Dead']) or ROLE_COLORS[role] or ROLE_COLORS['Innocent'];
						if wantChams then
							local hl = chamsMap[plr];
							if (not hl or (hl['Parent'] ~= ch)) then
								if hl then
									pcall(function()
										hl:Destroy();
									end);
								end
								hl = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\142\245\222\51\15\57\24\174\232", "\127\198\156\185\91\99\80"));
								hl['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\202\57\197\245\170\5\32\236\250\22\201\211\175\10\52", "\190\149\122\172\144\199\107\89");
								hl['Adornee'] = ch;
								hl['DepthMode'] = Enum['HighlightDepthMode']['AlwaysOnTop'];
								hl['Parent'] = ch;
								chamsMap[plr] = hl;
							end
							hl['FillColor'] = col;
							hl['OutlineColor'] = Color3.new(1, 1, 1);
							hl['FillTransparency'] = (dead and 0.78) or 0.52;
							hl['OutlineTransparency'] = (dead and 0.45) or 0.08;
						elseif chamsMap[plr] then
							pcall(function()
								chamsMap[plr]:Destroy();
							end);
							chamsMap[plr] = nil;
						end
						if HAS_DRAWING then
							local e = espPool[plr];
							if not e then
								e = createEspEntry();
								espPool[plr] = e;
							end
							local topW = ((head and head['Position']) or (hrp['Position'] + Vector3.new(0, 2, 0))) + Vector3.new(0, 1.15, 0);
							local botW = hrp['Position'] - Vector3.new(0, 3, 0);
							local topP, topOn = cam:WorldToViewportPoint(topW);
							local botP, botOn = cam:WorldToViewportPoint(botW);
							local midP, midOn = cam:WorldToViewportPoint(hrp.Position);
							if (midOn and (midP['Z'] > 0) and (topOn or botOn)) then
								if e['arrow'] then
									e['arrow']['Visible'] = false;
								end
								if e['arrowOut'] then
									e['arrowOut']['Visible'] = false;
								end
								if not wantBoxes then
									hideEspEntry(e);
								else
									local h = snapPx(math.max(16, math.abs(botP['Y'] - topP['Y'])));
									local w = snapPx(math.max(10, h * 0.6));
									local x = snapPx(midP['X'] - (w * 0.5));
									local y = snapPx(topP.Y);
									if (boxStyle == LUAOBFUSACTOR_DECRYPT_STR_0("\20\16\253\242", "\158\82\101\145\158")) then
										for _, l in ipairs(e.corners) do
											l['Visible'] = false;
										end
										for _, l in ipairs(e.cornerOuts) do
											l['Visible'] = false;
										end
										e['boxFill']['Position'] = Vector2.new(x, y);
										e['boxFill']['Size'] = Vector2.new(w, h);
										e['boxFill']['Color'] = col;
										e['boxFill']['Visible'] = true;
										e['boxOut']['Position'] = Vector2.new(x, y);
										e['boxOut']['Size'] = Vector2.new(w, h);
										e['boxOut']['Visible'] = true;
										e['box']['Position'] = Vector2.new(x, y);
										e['box']['Size'] = Vector2.new(w, h);
										e['box']['Color'] = col;
										e['box']['Visible'] = true;
									elseif (boxStyle == LUAOBFUSACTOR_DECRYPT_STR_0("\83\241\16\24\65\98", "\36\16\158\98\118")) then
										e['box']['Visible'] = false;
										e['boxOut']['Visible'] = false;
										e['boxFill']['Position'] = Vector2.new(x, y);
										e['boxFill']['Size'] = Vector2.new(w, h);
										e['boxFill']['Color'] = col;
										e['boxFill']['Visible'] = true;
										local cw = snapPx(math.max(4, w * 0.27));
										local chh = snapPx(math.max(4, h * 0.24));
										local segs = {{Vector2.new(x, y),Vector2.new(x + cw, y)},{Vector2.new(x, y),Vector2.new(x, y + chh)},{Vector2.new(x + w, y),Vector2.new((x + w) - cw, y)},{Vector2.new(x + w, y),Vector2.new(x + w, y + chh)},{Vector2.new(x, y + h),Vector2.new(x + cw, y + h)},{Vector2.new(x, y + h),Vector2.new(x, (y + h) - chh)},{Vector2.new(x + w, y + h),Vector2.new((x + w) - cw, y + h)},{Vector2.new(x + w, y + h),Vector2.new(x + w, (y + h) - chh)}};
										for i = 1, 8 do
											e['cornerOuts'][i]['From'] = segs[i][1];
											e['cornerOuts'][i]['To'] = segs[i][2];
											e['cornerOuts'][i]['Visible'] = true;
											e['corners'][i]['From'] = segs[i][1];
											e['corners'][i]['To'] = segs[i][2];
											e['corners'][i]['Color'] = col;
											e['corners'][i]['Visible'] = true;
										end
									else
										e['box']['Visible'] = false;
										e['boxOut']['Visible'] = false;
										e['boxFill']['Visible'] = false;
										for _, l in ipairs(e.corners) do
											l['Visible'] = false;
										end
										for _, l in ipairs(e.cornerOuts) do
											l['Visible'] = false;
										end
									end
									e['name']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\133\5\131\192\29\251\26", "\133\160\118\163\155\56\136\71"), plr.Name, (dead and LUAOBFUSACTOR_DECRYPT_STR_0("\210\167\112\246", "\213\150\194\17\146\214\127")) or role);
									e['name']['Position'] = Vector2.new(x + (w * 0.5), y - 16);
									e['name']['Color'] = col;
									e['name']['Visible'] = true;
									e['meta']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\94\173\169", "\86\123\201\196\180\38\196\194"), math.floor(dist));
									e['meta']['Position'] = Vector2.new(x + (w * 0.5), y + h + 3);
									e['meta']['Color'] = Color3.fromRGB(220, 230, 255);
									e['meta']['Visible'] = true;
								end
							else
								hideEspEntry(e);
								if (State['EspArrows'] and not dead and ((role == LUAOBFUSACTOR_DECRYPT_STR_0("\218\253\203\171\242\250\220\189", "\207\151\136\185")) or (role == LUAOBFUSACTOR_DECRYPT_STR_0("\155\139\45\144\125\126\119", "\17\200\227\72\226\20\24")) or (role == LUAOBFUSACTOR_DECRYPT_STR_0("\152\68\9\216", "\159\208\33\123\183\169\145\143")))) then
									local rel = cam['CFrame']:PointToObjectSpace(hrp.Position);
									local ang = math.atan2(rel.Y, rel.X);
									local dir2D = Vector2.new(math.cos(ang), -math.sin(ang));
									if (dir2D['Magnitude'] > 0.01) then
										dir2D = dir2D['Unit'];
										local rad = math.min(vp.X, vp.Y) * 0.36;
										local tip = vpCenter + (dir2D * rad);
										local perp = Vector2.new(-dir2D['Y'], dir2D.X);
										e['arrowOut']['PointA'] = tip + (dir2D * 2);
										e['arrowOut']['PointB'] = (tip - (dir2D * 15)) + (perp * 8.5);
										e['arrowOut']['PointC'] = (tip - (dir2D * 15)) - (perp * 8.5);
										e['arrowOut']['Visible'] = true;
										e['arrow']['PointA'] = tip;
										e['arrow']['PointB'] = (tip - (dir2D * 13)) + (perp * 6.5);
										e['arrow']['PointC'] = (tip - (dir2D * 13)) - (perp * 6.5);
										e['arrow']['Color'] = col;
										e['arrow']['Visible'] = true;
									end
								end
							end
						end
					end
				end
			end
		end
		State['EspDrawnCount'] = drawnCount;
		for p, hl in pairs(chamsMap) do
			if not seen[p] then
				pcall(function()
					hl:Destroy();
				end);
				chamsMap[p] = nil;
			end
		end
		for p, e in pairs(espPool) do
			if not seen[p] then
				if not p['Parent'] then
					destroyEspEntry(e);
					espPool[p] = nil;
				else
					hideEspEntry(e);
				end
			end
		end
	end
	local drop = (State['GunEspEnabled'] and not State['Unloaded'] and findGunDropPart(false)) or nil;
	if drop then
		if (not gunCham or (gunCham['Adornee'] ~= drop)) then
			if gunCham then
				pcall(function()
					gunCham:Destroy();
				end);
			end
			gunCham = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\218\83\63\62\254\83\63\62\230", "\86\146\58\88"));
			gunCham['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\103\252\227\197\163\231\47\221\77\209\201\200\175\228", "\154\56\191\138\160\206\137\86");
			gunCham['Adornee'] = drop;
			gunCham['DepthMode'] = Enum['HighlightDepthMode']['AlwaysOnTop'];
			gunCham['FillColor'] = Color3.fromRGB(255, 215, 70);
			gunCham['OutlineColor'] = Color3.new(1, 1, 1);
			gunCham['FillTransparency'] = 0.25;
			gunCham['Parent'] = drop;
		end
		if gunDrawLabel then
			local sp, onScr = cam:WorldToViewportPoint(drop['Position'] + Vector3.new(0, 1.5, 0));
			if (onScr and (sp['Z'] > 0)) then
				gunDrawLabel['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\161\108\219\199\88\8\174\252\198\98\176\131\113\7", "\172\230\57\149\231\28\90\225"), math.floor((drop['Position'] - camPos).Magnitude));
				gunDrawLabel['Position'] = Vector2.new(sp.X, sp.Y);
				gunDrawLabel['Visible'] = true;
			else
				gunDrawLabel['Visible'] = false;
			end
		end
	else
		if gunCham then
			pcall(function()
				gunCham:Destroy();
			end);
			gunCham = nil;
		end
		if gunDrawLabel then
			gunDrawLabel['Visible'] = false;
		end
	end
	stepCoinEsp(camPos);
end
local function captureLighting()
	if savedLighting then
		return;
	end
	savedLighting = {[LUAOBFUSACTOR_DECRYPT_STR_0("\33\166\137\209\35\239\11\167\131", "\187\98\202\230\178\72")]=Lighting['ClockTime'],[LUAOBFUSACTOR_DECRYPT_STR_0("\0\236\166\57\79\47\245", "\42\65\129\196\80")]=Lighting['Ambient'],[LUAOBFUSACTOR_DECRYPT_STR_0("\45\95\73\222\24\8\16\207\15\72\84\223\25\19", "\142\98\42\61\186\119\103\98")]=Lighting['OutdoorAmbient'],[LUAOBFUSACTOR_DECRYPT_STR_0("\26\173\11\15\48\171\12\13\43\172", "\104\88\223\98")]=Lighting['Brightness'],[LUAOBFUSACTOR_DECRYPT_STR_0("\99\251\237\204\3\225\119\255\227\202\13\250\87", "\141\36\151\130\174\98")]=Lighting['GlobalShadows'],[LUAOBFUSACTOR_DECRYPT_STR_0("\162\117\197\40\138\126", "\109\228\26\162")]=Lighting['FogEnd'],[LUAOBFUSACTOR_DECRYPT_STR_0("\120\234\250\75\244\231\76\241", "\134\62\133\157\24\128")]=Lighting['FogStart']};
end
local function applyWorldColor()
	if ((not State['ColorEnabled'] and not State['Fullbright']) or State['Unloaded']) then
		return;
	end
	captureLighting();
	if State['ColorEnabled'] then
		local preset = COLOR_PRESETS[State['ColorPresetIdx']] or COLOR_PRESETS[1];
		if (not customCC or not customCC['Parent']) then
			customCC = Lighting:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\56\134\19\220\34\191\207\36\170\22\214\61\146\245", "\182\103\197\122\185\79\209"));
			if not customCC then
				customCC = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\208\136\237\120\18\107\252\149\243\114\3\92\250\136\239\82\6\78\246\132\245", "\40\147\231\129\23\96"));
				customCC['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\74\219\133\64\182\162\197\86\247\128\74\169\143\255", "\188\21\152\236\37\219\204");
				customCC['Parent'] = Lighting;
			end
		end
		local isCustom = preset['Name'] == LUAOBFUSACTOR_DECRYPT_STR_0("\99\252\36\24\79\228", "\108\32\137\87");
		customCC['Enabled'] = true;
		customCC['Brightness'] = (isCustom and 0.04) or preset['Bright'];
		customCC['Contrast'] = (isCustom and (State['ColorContrastStep'] * 0.05)) or preset['Contrast'];
		customCC['Saturation'] = (isCustom and (State['ColorSatStep'] * 0.1)) or preset['Sat'];
		customCC['TintColor'] = (isCustom and Color3.fromRGB(State.ColorTintR, State.ColorTintG, State.ColorTintB)) or preset['Tint'];
		Lighting['ClockTime'] = (isCustom and State['ColorClockHour']) or preset['Clock'];
		Lighting['Ambient'] = (isCustom and customCC['TintColor']) or preset['Amb'];
		Lighting['OutdoorAmbient'] = (isCustom and customCC['TintColor']) or preset['Out'];
		if State['ColorNoFog'] then
			Lighting['FogStart'] = 1000000;
			Lighting['FogEnd'] = 20000000;
		end
	elseif customCC then
		pcall(function()
			customCC:Destroy();
		end);
		customCC = nil;
	end
	if State['Fullbright'] then
		Lighting['Brightness'] = 2;
		Lighting['GlobalShadows'] = false;
		Lighting['Ambient'] = Color3.fromRGB(220, 220, 220);
		Lighting['OutdoorAmbient'] = Color3.fromRGB(220, 220, 220);
	end
end
local function restoreWorldColor()
	if customCC then
		pcall(function()
			customCC:Destroy();
		end);
		customCC = nil;
	end
	if savedLighting then
		Lighting['ClockTime'] = savedLighting['ClockTime'];
		Lighting['Ambient'] = savedLighting['Ambient'];
		Lighting['OutdoorAmbient'] = savedLighting['OutdoorAmbient'];
		Lighting['Brightness'] = savedLighting['Brightness'];
		Lighting['GlobalShadows'] = savedLighting['GlobalShadows'];
		Lighting['FogEnd'] = savedLighting['FogEnd'];
		Lighting['FogStart'] = savedLighting['FogStart'];
		savedLighting = nil;
	end
end
local combatTab = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\137\231\13\164\46\237", "\57\202\136\96\198\79\153\43"), "C");
local farmTab = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\138\54\190\168\205\129\249\185\46", "\152\203\67\202\199\237\199"), "F");
local visualTab = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\204\74\179\26\30\121\106", "\134\154\35\192\111\127\21\25"), "V");
local playerTab = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\136\42\8\19\37\192", "\178\216\70\105\106\64"), "P");
local sessionTab = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\12\46\105\229\192\218\218", "\224\95\75\26\150\169\181\180"), "S");
local hubTab = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\35\207\218", "\22\107\186\184\72\36\204"), "H");
local silentMod = hub:CreateModuleCard(combatTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\201\188\41\75", "\110\135\221\68\46")]=LUAOBFUSACTOR_DECRYPT_STR_0("\208\63\0\238\192\167\123\194\63\1", "\91\131\86\108\139\174\211"),[LUAOBFUSACTOR_DECRYPT_STR_0("\223\46\171\20", "\61\155\75\216\119")]=LUAOBFUSACTOR_DECRYPT_STR_0("\54\174\182\53\74\12\222\16\184\242\27\77\7\157\23\163\189\40\75\73\155\68\128\188\53\94\12\157\16\163\160\51\79\26\157\0\162\160\57\91\29\209\29\235\189\50\76\6\157\16\170\160\59\93\29\157\13\165\161\53\92\12\157\34\132\132", "\189\100\203\210\92\56\105"),[LUAOBFUSACTOR_DECRYPT_STR_0("\7\80\238\27\59\80\233\61\60", "\72\79\49\157")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\161\190\56\168\129\177\61\143\156\177\37\169\155", "\220\232\208\81")]=LUAOBFUSACTOR_DECRYPT_STR_0("\220\186\233\53", "\193\149\222\133\80\76\58"),[LUAOBFUSACTOR_DECRYPT_STR_0("\227\69\95\211\200\89\74\214", "\178\166\61\47")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\210\68\225\110\195\63\247\101\230", "\94\155\42\136\26\170")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\171\49\5\189\133\49\33\176\128", "\213\228\95\70")]=function(v)
	State['SilentAimEnabled'] = v;
end});
local partBtn = nil;
silentMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\30\186\208\131\114\62\251\242\133\101\62", "\23\74\219\162\228"), TARGET_PARTS[State['SilentTargetPartIdx']], function()
	State['SilentTargetPartIdx'] = (State['SilentTargetPartIdx'] % #TARGET_PARTS) + 1;
	setBtnText(partBtn, TARGET_PARTS[State['SilentTargetPartIdx']]);
end);
partBtn = wireCycleLabel(silentMod, TARGET_PARTS[State['SilentTargetPartIdx']]);
silentMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\10\239\74\170\53\45\166\96\128\13\121\174\86\183\114", "\91\89\134\38\207"), 40, 600, State.SilentAimFOV, function(v)
	State['SilentAimFOV'] = v;
end);
silentMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\96\252\201\33\83\246\8\114\174\235\63\1\211\43\65", "\71\36\142\168\86\115\176"), State.SilentShowFOV, function(v)
	State['SilentShowFOV'] = v;
end);
silentMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\247\168\102\255\32\182\87\71\220\164\50\247\70\247", "\41\191\193\18\223\99\222\54"), 10, 100, State.SilentHitChance, function(v)
	State['SilentHitChance'] = v;
end);
silentMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\157\47\212\35\168\162\42\206\62\179\235\5\207\47\169\160\102\143\6\133\152\111", "\202\203\70\167\74"), State.SilentVisCheck, function(v)
	State['SilentVisCheck'] = v;
end);
silentMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\5\6\210\60\99\41\65\250\28\71\108\45\213\62\120\56", "\17\76\97\188\83"), State.SilentIgnoreFOV, function(v)
	State['SilentIgnoreFOV'] = v;
end);
local sheriffMod = hub:CreateModuleCard(combatTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\171\38\212\50", "\195\229\71\185\87\80\227\43")]=LUAOBFUSACTOR_DECRYPT_STR_0("\211\244\5\66\230\230\250\64\22\175\200\249\18\95", "\143\128\156\96\48"),[LUAOBFUSACTOR_DECRYPT_STR_0("\156\212\227\17", "\119\216\177\144\114")]=LUAOBFUSACTOR_DECRYPT_STR_0("\234\40\244\71\219\40\185\67\192\36\251\77\221\101\185\81\192\37\252\76\221\105\212\87\219\45\252\80\204\59\185\81\193\38\237\14\137\5\214\113\137\40\236\86\198\100\234\74\198\38\237\2\143\105\222\87\199\13\235\77\217\105\254\80\200\43", "\34\169\73\153"),[LUAOBFUSACTOR_DECRYPT_STR_0("\130\237\24\184\190\237\31\158\185", "\235\202\140\107")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\37\122\61\188\224\38\251\246\24\117\32\189\250", "\165\108\20\84\200\137\71\151")]=LUAOBFUSACTOR_DECRYPT_STR_0("\83\176\39\141", "\232\26\212\75"),[LUAOBFUSACTOR_DECRYPT_STR_0("\18\81\98\233\249\51\76\118", "\151\87\41\18\136")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\114\161\195\196\247\90\163\229\222", "\158\59\207\170\176")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\96\80\16\65\141\65\89\54\77", "\236\47\62\83\41")]=function(v)
	State['AimbotEnabled'] = v;
end});
local aimModeBtn = nil;
sheriffMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\219\160\45\123\135\141\254\172", "\226\154\201\64\91\202"), AIM_MODES[State['AimModeIdx']], function()
	State['AimModeIdx'] = (State['AimModeIdx'] % #AIM_MODES) + 1;
	setBtnText(aimModeBtn, AIM_MODES[State['AimModeIdx']]);
end);
aimModeBtn = wireCycleLabel(sheriffMod, AIM_MODES[State['AimModeIdx']]);
sheriffMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\242\68\18\23\94\180\207\76\14\11\10\244\144\20\46\22\75\172\136", "\220\161\41\125\120\42"), 1, 15, State.AimSmooth, function(v)
	State['AimSmooth'] = v;
end);
sheriffMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\154\94\150\78\142\112\164\7\169\98\224\70\172\105\233", "\110\220\17\192"), 40, 400, State.AimFOV, function(v)
	State['AimFOV'] = v;
end);
sheriffMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\68\107\49\30\226\52\229\174\123\119\116\82\230\36\184", "\199\20\25\84\122\139\87\145"), 0, 220, State.PredictMs, function(v)
	State['PredictMs'] = v;
end);
sheriffMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\116\1\210\185\91\204\104\63\157\141\18\248\68\5\216", "\138\39\105\189\206\123"), State.ShowFOV, function(v)
	State['ShowFOV'] = v;
end);
sheriffMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\62\18\157\34\179\202\199\240\16\19\201\0\230\235\203\250\13\2\155\109\187\213\224\204\86", "\159\127\103\233\77\147\153\175"), State.AutoShootMurd, function(v)
	State['AutoShootMurd'] = v;
end);
sheriffMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\38\229\240\165\0\236\21\241\230\234\100\217\8\224\244\175\68\139\32\229\234", "\171\103\144\132\202\32"), State.AutoGrabGun, function(v)
	State['AutoGrabGun'] = v;
end);
sheriffMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\35\38\229\9\30\59\169\63\24\32\230\24\80\2\252\30\20\42\251\9\2\111\199\3\7", "\108\112\79\137"), LUAOBFUSACTOR_DECRYPT_STR_0("\12\202\123\39\185", "\85\95\162\20\72\205\97\137"), function()
	task.spawn(shootMurderer, false);
end);
sheriffMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\208\239\43\222\77\220\223\248\237\58\217\9\184\234\226\243\106\242\2\239", "\173\151\157\74\188\109\152"), LUAOBFUSACTOR_DECRYPT_STR_0("\3\26\57\223", "\147\68\104\88\189\188\52\181"), function()
	task.spawn(grabDroppedGun);
end);
local murdMod = hub:CreateModuleCard(combatTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\52\137\134\213", "\176\122\232\235")]=LUAOBFUSACTOR_DECRYPT_STR_0("\173\96\40\75\235\146\112\40", "\142\224\21\90\47"),[LUAOBFUSACTOR_DECRYPT_STR_0("\80\209\52\85", "\229\20\180\71\54\196\235")]=LUAOBFUSACTOR_DECRYPT_STR_0("\2\112\200\229\240\234\139\32\114\205\163\244\191\146\40\50\129\240\252\166\133\39\106\129\232\251\163\134\44\62\213\235\231\165\151\105\56\129\240\226\175\133\57", "\224\73\30\161\131\149\202"),[LUAOBFUSACTOR_DECRYPT_STR_0("\217\228\226\99\229\228\229\69\226", "\48\145\133\145")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\115\66\188\250\216\45\86\127\161\239\197\57\73", "\76\58\44\213\142\177")]=LUAOBFUSACTOR_DECRYPT_STR_0("\226\32\30\40", "\24\171\68\114\77"),[LUAOBFUSACTOR_DECRYPT_STR_0("\202\5\64\83\137\218\1\169", "\205\143\125\48\50\231\190\100")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\232\169\29\17\232\226\211\141\207", "\194\161\199\116\101\129\131\191")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\195\42\235\160\246\172\235\33\204", "\194\140\68\168\200\151")]=function(v)
	State['KillAuraEnabled'] = v;
end});
murdMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\105\242\217\41\181\99\238\199\36\181\112\250\219\34\240\2\179\198\49\224\70\232\156", "\149\34\155\181\69"), 6, 24, State.AuraRange, function(v)
	State['AuraRange'] = v;
end);
murdMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\34\232\193\245\67\216\196\239\10\237\149\209\13\244\211\255\67\251\218\232\67\220\192\232\2", "\154\99\157\181"), State.AutoEquipKnife, function(v)
	State['AutoEquipKnife'] = v;
end);
murdMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\190\6\224\165\226\153\79\199\174\229\139\10\172\148\228\159\0\251\224\205\132\2", "\140\237\111\140\192"), State.SilentThrowAim, function(v)
	State['SilentThrowAim'] = v;
end);
murdMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\45\16\113\20\70\56\113\20\70\42\106\29\3\9", "\120\102\121\29"), State.KillAllEnabled, function(v)
	State['KillAllEnabled'] = v;
end);
murdMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\152\235\171\52\187\163\146\53\165\229\188\123\173\247\249\21\169\226\171\62\191\247", "\91\204\131\217"), LUAOBFUSACTOR_DECRYPT_STR_0("\250\247\71\219\164", "\158\174\159\53\180\211\189"), function()
	local ch = LocalPlayer['Character'];
	local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\122\232\224\220\121\186\91\249\223\210\120\161\98\252\255\201", "\213\50\157\141\189\23"));
	local knife = getEquippedOrEquip(LUAOBFUSACTOR_DECRYPT_STR_0("\213\40\141\166\119", "\196\158\70\228\192\18"));
	if not (hrp and knife) then
		return;
	end
	local events = knife:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\111\73\20\64\205\89", "\185\42\63\113\46"));
	local thrown = events and events:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\255\211\40\63\30\224\213\51\54\12\218", "\123\180\189\65\89"));
	local handle = knife:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\234\141\254\224\133\199", "\233\162\236\144\132"));
	if not (thrown and handle) then
		return;
	end
	local best, bestD = nil, math['huge'];
	for _, plr in ipairs(Players:GetPlayers()) do
		if ((plr ~= LocalPlayer) and isPlayerAliveInRound(plr)) then
			local pRoot = plr['Character'] and plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\154\209\243\27\183\249\86\182\246\241\21\173\198\94\160\208", "\63\210\164\158\122\217\150"));
			if pRoot then
				local d = (pRoot['Position'] - hrp['Position'])['Magnitude'];
				if (d < bestD) then
					bestD = d;
					best = pRoot;
				end
			end
		end
	end
	if best then
		local pred = best['Position'] + ((best['AssemblyLinearVelocity'] or Vector3['zero']) * (State['PredictMs'] / 1000));
		thrown:FireServer(handle.CFrame, CFrame.new(pred));
	end
end);
local farmMod = hub:CreateModuleCard(farmTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\29\202\251\233", "\152\83\171\150\140\41")]=LUAOBFUSACTOR_DECRYPT_STR_0("\161\234\138\61\148\93\72\176\234\150\61\208\91\46\131\247\142", "\104\226\133\227\83\180\123"),[LUAOBFUSACTOR_DECRYPT_STR_0("\39\14\48\83", "\48\99\107\67")]=LUAOBFUSACTOR_DECRYPT_STR_0("\237\182\120\213\41\54\221\167\109\192\40\127\158\181\112\223\34\111\214\230\105\199\40\126\208\230\126\223\36\117\158\165\114\220\33\126\221\178\114\194\109\108\215\178\117\144\47\122\217\230\126\209\61\59\152\230\92\222\57\114\147\135\91\251", "\27\190\198\29\176\77"),[LUAOBFUSACTOR_DECRYPT_STR_0("\199\74\238\7\189\79\251\94\238", "\46\143\43\157\84\201")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\126\118\95\214\86\18\196\100\108\87\214\74\0", "\168\55\24\54\162\63\115")]=LUAOBFUSACTOR_DECRYPT_STR_0("\62\254\44\133", "\174\119\154\64\224\178"),[LUAOBFUSACTOR_DECRYPT_STR_0("\15\102\213\122\11\163\31\224", "\132\74\30\165\27\101\199\122")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\6\233\246\179\174\180\184\0\233", "\212\79\135\159\199\199\213")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\86\174\150\79\93\217\31\124\164", "\120\25\192\213\39\60\183")]=function(v)
	State['CoinFarmEnabled'] = v;
	if (not v and activeTween) then
		pcall(function()
			activeTween:Cancel();
		end);
		activeTween = nil;
		farmBusy = false;
	end
end});
farmMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\44\87\58\77\22\0\12\88\29\69\59\8\80\83\43\93\28\83\112\91\81", "\40\120\32\95"), 14, 38, State.CoinFarmSpeed, function(v)
	State['CoinFarmSpeed'] = v;
end);
farmMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\25\164\48\116\239\61\59\172\121\86\166\18\51\191", "\127\90\203\89\26\207"), 20, 60, State.CoinBagLimit, function(v)
	State['CoinBagLimit'] = v;
end);
farmMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\243\58\172\199\0\237\157\2\167\194\5\248\157\19\174\217\4\244\211\50", "\157\189\85\207\171\105"), State.NoclipInFarm, function(v)
	State['NoclipInFarm'] = v;
end);
farmMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\244\164\203\176\23\134\150\208\176\13\134\131\217\178\67\224\180\212\185", "\99\166\193\184\213"), State.ResetOnBagFull, function(v)
	State['ResetOnBagFull'] = v;
end);
farmMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\247\185\148\178\65\171\240\156\192\146\8\134\211", "\234\182\215\224\219\108"), State.AntiAfkEnabled, function(v)
	State['AntiAfkEnabled'] = v;
end);
local initialPlrNames = getOtherPlayerNames();
State['SelectedPlayerName'] = initialPlrNames[1];
local utilMod = hub:CreateModuleCard(farmTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\238\128\182\48", "\85\160\225\219")]=LUAOBFUSACTOR_DECRYPT_STR_0("\104\0\143\204\38\211\89\72\69\197\137\16\208\66\82\2", "\43\60\101\227\169\86\188"),[LUAOBFUSACTOR_DECRYPT_STR_0("\84\205\194\188", "\87\16\168\177\223\58\172\217")]=LUAOBFUSACTOR_DECRYPT_STR_0("\0\204\75\218\62\32\141\73\209\58\45\200\75\157\61\56\196\87\218\119\116\225\86\210\43\116\235\85\212\53\51\129\25\251\55\61\195\94\157\26\56\193\21\157\41\59\193\92\157\61\56\196\87\218\40\116\139\25\201\62\56\200\73\210\41\32\222", "\91\84\173\57\189"),[LUAOBFUSACTOR_DECRYPT_STR_0("\56\184\31\207\180\215\4\172\31", "\182\112\217\108\156\192")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\131\6\65\251\130\171\4\123\251\138\190\29\91", "\235\202\104\40\143")]=LUAOBFUSACTOR_DECRYPT_STR_0("\63\142\26\189\20", "\217\109\235\123"),[LUAOBFUSACTOR_DECRYPT_STR_0("\15\136\109\101\103\217\217\190\47", "\221\71\233\30\54\16\176\173")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\17\228\78\190\58\248\91\187", "\223\84\156\62")]=true});
local playerDrop = utilMod:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\226\253\240\218\178\47\150\204\238\220\174\62\196", "\91\182\156\130\189\215"), initialPlrNames, 1, function(_, val)
	State['SelectedPlayerName'] = tostring(val or "");
end);
local function syncPlayerDropdown()
	if (State['Unloaded'] or not playerDrop) then
		return;
	end
	local names = getOtherPlayerNames();
	local newIdx = 1;
	for i = 1, #names do
		if (names[i] == State['SelectedPlayerName']) then
			newIdx = i;
			break;
		end
	end
	State['SelectedPlayerName'] = names[newIdx];
	playerDrop.SetOptions(names, newIdx);
end
trackConn(Players['PlayerAdded']:Connect(function()
	task.defer(syncPlayerDropdown);
end));
trackConn(Players['PlayerRemoving']:Connect(function()
	task.defer(syncPlayerDropdown);
end));
utilMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\88\127\165\91\121\51\136\64\108\114\184\92\113\125\236\29\109\58", "\53\30\19\204"), 1, 10, State.FlingDuration, function(v)
	State['FlingDuration'] = v;
end);
utilMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\223\236\121\138\160\185\211\117\136\162\250\244\117\128\231\201\236\113\157\162\235", "\199\153\128\16\228"), LUAOBFUSACTOR_DECRYPT_STR_0("\247\38\236\23\160", "\199\177\74\133\121"), function()
	local target = findPlayerByName(State.SelectedPlayerName);
	if not target then
		setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\150\198\252\232\54\202\35\188\137\168\255\37\193\47\172", "\74\216\169\220\158\87\166"));
		return;
	end
	setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\206\47\26\34\93\225\45\20\108", "\58\136\67\115\76") .. target['Name']);
	task.spawn(function()
		flingPlayer(target, State.FlingDuration);
		setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\195\175\217\93\156", "\61\145\202\184\57\229\64\203"));
	end);
end);
utilMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\112\93\134\87\28\116\133\78\82\85\201\116\89\94\140\68\72\87\141\7\108\94\136\94\89\64", "\39\60\50\233"), State.LoopFlingOn, function(v)
	State['LoopFlingOn'] = v;
	if not v then
		State['FlingAbort'] = true;
		setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\40\54\162\40\155", "\195\122\83\195\76\226\72\210"));
	else
		task.spawn(function()
			while State['LoopFlingOn'] and not State['Unloaded'] do
				local target = findPlayerByName(State.SelectedPlayerName);
				if (target and target['Character'] and target['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\204\193\54\255\47\235\221\63\204\46\235\192\11\255\51\240", "\65\132\180\91\158"))) then
					setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\41\115\222\62\69\90\221\39\11\123\139\110", "\78\101\28\177") .. target['Name']);
					flingPlayer(target, math.min(2, State['FlingDuration'] or 3));
					task.wait(0.25);
				else
					setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\18\181\233\69\44\186\231\17\35\187\242\17\49\181\242\86\32\160\174\31\107", "\49\69\212\128"));
					task.wait(0.5);
				end
			end
			if not State['Unloaded'] then
				setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\37\9\209\246\248", "\129\119\108\176\146"));
			end
		end);
	end
end);
utilMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\8\202\11\200\53\1\14\40\143\19\194\101\61\25\48\202\4\217\32\10\92\12\195\6\212\32\28", "\124\92\175\103\173\69\110"), LUAOBFUSACTOR_DECRYPT_STR_0("\245\8", "\87\161\88\99"), function()
	local target = findPlayerByName(State.SelectedPlayerName);
	if target then
		tpToPlayer(target);
	else
		setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\60\246\175\218\182\220\42\22\185\251\205\165\215\38\6", "\67\114\153\143\172\215\176"));
	end
end);
utilMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\152\174\231\0\185\226\195\27\172\166\235\28\187\176", "\110\222\194\142"), LUAOBFUSACTOR_DECRYPT_STR_0("\49\213\18\167\85", "\193\119\185\123\201\50"), function()
	local m = findRolePlayer(LUAOBFUSACTOR_DECRYPT_STR_0("\90\29\235\34\10\107\26\101", "\127\23\104\153\70\111\25"));
	if m then
		setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\47\11\175\161\44\37\185\180\73\42\179\189\47\41\165\182\27", "\211\105\103\198\207\75\76\215"));
		task.spawn(function()
			flingPlayer(m, State.FlingDuration);
			setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\252\162\177\235\103", "\214\174\199\208\143\30\108\218"));
		end);
	end
end);
utilMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\55\136\2\164\162\22\235\65\20\150\2\172\163\22\151\9\57\129\25\165", "\41\113\228\107\202\197\54\184"), LUAOBFUSACTOR_DECRYPT_STR_0("\92\129\49\82\125", "\60\26\237\88"), function()
	local s = findRolePlayer(LUAOBFUSACTOR_DECRYPT_STR_0("\235\34\113\244\167\222\44", "\206\184\74\20\134")) or findRolePlayer(LUAOBFUSACTOR_DECRYPT_STR_0("\16\225\252\190", "\172\88\132\142\209\147\42\88"));
	if s then
		setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\161\134\197\3\49\252\176\128\202\255\5\51\231\183\129\140", "\222\231\234\172\109\86\149"));
		task.spawn(function()
			flingPlayer(s, State.FlingDuration);
			setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\223\234\193\28\244", "\120\141\143\160"));
		end);
	end
end);
utilMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\102\160\191\92\71\236\151\94\76\236\249\18\115\184\185\66\0\138\186\91\78\171\246\115\76\160", "\50\32\204\214"), LUAOBFUSACTOR_DECRYPT_STR_0("\167\75\57", "\113\230\39\85\25\211"), function()
	if State['FlingAllActive'] then
		State['FlingAllActive'] = false;
		State['FlingAbort'] = true;
		setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\237\175\9\248\55\206\175", "\43\190\219\102\136\71\171\203"));
	else
		setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\4\114\57\87\37\119\62\94\98\95\60\85", "\57\66\30\80"));
		task.spawn(function()
			flingAllPlayers();
			if not State['Unloaded'] then
				setStatus(utilMod, LUAOBFUSACTOR_DECRYPT_STR_0("\27\221\161\17\157", "\228\73\184\192\117\228\89\148"));
			end
		end);
	end
end);
utilMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\251\140\121\17\223\134\103\0\143\157\122\84\235\155\122\4\223\140\113\84\232\156\123", "\116\175\233\21"), LUAOBFUSACTOR_DECRYPT_STR_0("\202\200", "\95\158\152\222\38\187\81"), function()
	local drop = findGunDropPart(true);
	local hrp = LocalPlayer['Character'] and LocalPlayer['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\208\168\56\179\173\199\241\185\7\189\172\220\200\188\39\166", "\168\152\221\85\210\195"));
	if (drop and hrp) then
		hrp['CFrame'] = drop['CFrame'] + Vector3.new(0, 3, 0);
	end
end);
utilMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\159\219\249\130\187\209\231\147\235\202\250\199\135\209\247\133\178", "\231\203\190\149"), LUAOBFUSACTOR_DECRYPT_STR_0("\249\13", "\123\173\93\131\145\220\149"), function()
	local lobby = Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\36\193\234\52\120\248\4\232\226\35\118\224", "\153\118\164\141\65\20"));
	local hrp = LocalPlayer['Character'] and LocalPlayer['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\198\39\139\227\249\15\231\54\180\237\248\20\222\51\148\246", "\96\142\82\230\130\151"));
	local sp = lobby and lobby:FindFirstChildWhichIsA(LUAOBFUSACTOR_DECRYPT_STR_0("\124\160\78\85\234\194\64\179\78\86\237\225\65", "\142\47\208\47\34\132"), true);
	if (hrp and sp) then
		hrp['CFrame'] = sp['CFrame'] + Vector3.new(0, 4, 0);
	end
end);
utilMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\194\187\8\7\75\83\228\170\68\22\84\28\215\189\16\11\77\89\182\147\5\18", "\60\150\222\100\98\59"), LUAOBFUSACTOR_DECRYPT_STR_0("\113\12", "\81\37\92\55\54\187\218"), function()
	local map = findActiveMap(true);
	local hrp = LocalPlayer['Character'] and LocalPlayer['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\40\81\160\54\143\15\77\169\5\142\15\80\157\54\147\20", "\225\96\36\205\87"));
	local spawns = map and map:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\218\182\67\110\114\92", "\105\137\198\34\25\28\47"));
	local sp = (spawns and spawns:FindFirstChildWhichIsA(LUAOBFUSACTOR_DECRYPT_STR_0("\51\168\82\115\240\16\187\85", "\160\113\201\33\22"), true)) or (map and map:FindFirstChildWhichIsA(LUAOBFUSACTOR_DECRYPT_STR_0("\246\89\191\162\153\172\198\76", "\205\180\56\204\199\201"), true));
	if (hrp and sp) then
		hrp['CFrame'] = sp['CFrame'] + Vector3.new(0, 4, 0);
	end
end);
local espMod = hub:CreateModuleCard(visualTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\173\223\49\29", "\120\227\190\92")]=LUAOBFUSACTOR_DECRYPT_STR_0("\15\83\19\126\99\121\234\210\125\26\95\88\43\93\212\241", "\130\93\60\127\27\67\60\185"),[LUAOBFUSACTOR_DECRYPT_STR_0("\108\55\43\77", "\29\40\82\88\46\128\35")]=LUAOBFUSACTOR_DECRYPT_STR_0("\22\80\198\25\4\170\62\87\155\46\9\189\41\76\210\27\78\145\53\75\219\30\4\182\47\5\220\20\6\176\55\76\211\21\21\171\119\5\214\18\25\189\40\9\148\25\8\171\47\68\218\30\4\248\125\5\213\15\19\183\44\86", "\216\91\37\180\125\97"),[LUAOBFUSACTOR_DECRYPT_STR_0("\13\119\15\240\67\36\98\9\208", "\55\69\22\124\163")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\81\221\85\252\214\112\92\199\108\210\72\253\204", "\148\24\179\60\136\191\17\48")]=LUAOBFUSACTOR_DECRYPT_STR_0("\155\46\245\165", "\150\210\74\153\192"),[LUAOBFUSACTOR_DECRYPT_STR_0("\198\208\40\139\123\126\177\231", "\212\131\168\88\234\21\26")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\108\122\128\152\49\38\73\91\135", "\71\37\20\233\236\88")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\226\72\147\30\65\226\75\89\201", "\60\173\38\208\118\32\140\44")]=function(v)
	State['EspEnabled'] = v;
	if not v then
		State['EspDrawnCount'] = 0;
		for p, hl in pairs(chamsMap) do
			pcall(function()
				hl:Destroy();
			end);
			chamsMap[p] = nil;
		end
		for _, e in pairs(espPool) do
			hideEspEntry(e);
		end
	end
end});
espMod:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\100\1\209\147\13\192\69\55", "\175\33\82\129\179\64"), ESP_MODES, State.EspModeIdx, function(idx)
	State['EspModeIdx'] = idx;
end);
local boxBtn = nil;
espMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\204\224\40\143\15\166\247\227\53", "\210\142\143\80\175\92"), BOX_STYLES[State['EspBoxStyleIdx']], function()
	State['EspBoxStyleIdx'] = (State['EspBoxStyleIdx'] % #BOX_STYLES) + 1;
	setBtnText(boxBtn, BOX_STYLES[State['EspBoxStyleIdx']]);
end);
boxBtn = wireCycleLabel(espMod, BOX_STYLES[State['EspBoxStyleIdx']]);
espMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\145\224\244\206\181\224\244\206\173\169\208\206\184\228\224", "\166\217\137\147"), State.EspChams, function(v)
	State['EspChams'] = v;
end);
espMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\204\165\116\181\242\84\230\166\124\230\208\84\241\172\101\181\177\14\200\166\107\230\195\73\239\166\97\239", "\38\131\195\18\198\145"), State.EspArrows, function(v)
	State['EspArrows'] = v;
end);
espMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\123\223\62\238\120\112\86\215\62\171\119\20\127\217\56\233\33\20\99\218\59\242\61\70\64", "\52\51\182\90\139\88"), State.EspHideDead, function(v)
	State['EspHideDead'] = v;
end);
espMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\219\184\200\167\103\255\170\196\230\77\245\188", "\35\150\217\176\135"), 100, 2000, State.EspMaxDist, function(v)
	State['EspMaxDist'] = v;
end);
local itemEspMod = hub:CreateModuleCard(visualTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\215\81\6\9", "\22\153\48\107\108\23\35")]=LUAOBFUSACTOR_DECRYPT_STR_0("\39\145\190\23\63\80\114\217\78\205\156\15\113\53\7\169\45\138\178\20\108\60", "\137\110\229\219\122\31\21\33"),[LUAOBFUSACTOR_DECRYPT_STR_0("\62\184\43\120", "\30\122\221\88\27\86\43\68")]=LUAOBFUSACTOR_DECRYPT_STR_0("\16\33\236\142\52\33\236\142\44\59\171\130\42\39\251\150\61\44\171\181\48\45\249\143\62\46\171\129\45\38\171\135\54\44\171\136\61\41\249\132\33\104\232\137\49\38\248", "\230\88\72\139"),[LUAOBFUSACTOR_DECRYPT_STR_0("\90\181\5\40\23\9\76\103\167", "\56\18\212\118\123\99\104")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\55\231\241\199\214\223\18\218\236\210\203\203\13", "\190\126\137\152\179\191")]=LUAOBFUSACTOR_DECRYPT_STR_0("\1\6\126\206", "\32\72\98\18\171\202"),[LUAOBFUSACTOR_DECRYPT_STR_0("\44\137\33\71\224\13\156\49\124", "\151\100\232\82\20")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\90\193\230\9\113\221\243\12", "\104\31\185\150")]=true});
itemEspMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\248\171\252\231\247\201\228\128\251\172\253\183\194\255\208\128\154\249\208\255\230\193\243", "\160\188\217\147\151\135\172\128"), State.GunEspEnabled, function(v)
	State['GunEspEnabled'] = v;
end);
itemEspMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\44\210\25\254\122\236\60\237\80\184\104\153\79\243\21\241\40\204\28\201\89", "\169\111\189\112\144\90"), State.CoinEspEnabled, function(v)
	State['CoinEspEnabled'] = v;
	if v then
		lastCoinEspAt = 0;
	else
		hideCoinEsp();
	end
end);
local colorMod = hub:CreateModuleCard(visualTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\227\130\40\168", "\226\173\227\69\205\223\224\105")]=LUAOBFUSACTOR_DECRYPT_STR_0("\111\49\48\87\203\91\123\49\46\84\221\91\30\126\4\116\249", "\123\56\94\66\59\175"),[LUAOBFUSACTOR_DECRYPT_STR_0("\222\70\96\226", "\225\154\35\19\129\122\158")]=LUAOBFUSACTOR_DECRYPT_STR_0("\121\15\231\88\231\167\192\38\95\19\238\67\230\171\144\50\79\12\231\85\231\238\215\60\78\76\171\84\224\244\196\59\87\64\255\94\251\243\156\116\84\15\171\81\250\224\144\114\26\3\234\90\240\245\209\116\124\47\221", "\84\58\96\139\55\149\135\176"),[LUAOBFUSACTOR_DECRYPT_STR_0("\59\62\176\51\90\206\42\6\44", "\94\115\95\195\96\46\175")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\106\69\54\41\39\44\139\211\87\74\43\40\61", "\128\35\43\95\93\78\77\231")]=LUAOBFUSACTOR_DECRYPT_STR_0("\148\15\51\39\18\106\243\228\62\47\54\18\108\233\138\24\57\58", "\201\196\125\86\84\119\30"),[LUAOBFUSACTOR_DECRYPT_STR_0("\230\246\20\190\205\234\1\187", "\223\163\142\100")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\171\24\202\165\177\131\26\236\191", "\216\226\118\163\209")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\145\254\56\9\86\126\56\187\244", "\95\222\144\123\97\55\16")]=function(v)
	State['ColorEnabled'] = v;
	if (v or State['Fullbright']) then
		applyWorldColor();
	else
		restoreWorldColor();
	end
end});
local colPresetBtn = nil;
colorMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\58\139\182\76\241\89\180\168\70\240\28\144", "\131\121\228\218\35"), COLOR_PRESETS[State['ColorPresetIdx']].Name, function()
	State['ColorPresetIdx'] = (State['ColorPresetIdx'] % #COLOR_PRESETS) + 1;
	setBtnText(colPresetBtn, COLOR_PRESETS[State['ColorPresetIdx']].Name);
	if State['ColorEnabled'] then
		applyWorldColor();
	end
end);
colPresetBtn = wireCycleLabel(colorMod, COLOR_PRESETS[State['ColorPresetIdx']].Name);
colorMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\255\197\46\13\123\9\208\215\42\21", "\123\185\176\66\97\25"), State.Fullbright, function(v)
	State['Fullbright'] = v;
	if (v or State['ColorEnabled']) then
		applyWorldColor();
	else
		restoreWorldColor();
	end
end);
colorMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\250\10\20\94\3\42\24\23\199\8", "\81\168\111\121\49\117\79\56"), State.ColorNoFog, function(v)
	State['ColorNoFog'] = v;
	if State['ColorEnabled'] then
		applyWorldColor();
	end
end);
colorMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\228\31\246\162\200\7\165\130\206\4\241\246\245", "\214\167\106\133"), 0, 255, State.ColorTintR, function(v)
	State['ColorTintR'] = v;
	State['ColorPresetIdx'] = #COLOR_PRESETS;
	setBtnText(colPresetBtn, LUAOBFUSACTOR_DECRYPT_STR_0("\10\45\95\91\59\114", "\185\73\88\44\47\84\31"));
	if State['ColorEnabled'] then
		applyWorldColor();
	end
end);
colorMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\171\194\9\180\220\242\200\227\19\174\199\191\175", "\159\232\183\122\192\179"), 0, 255, State.ColorTintG, function(v)
	State['ColorTintG'] = v;
	State['ColorPresetIdx'] = #COLOR_PRESETS;
	setBtnText(colPresetBtn, LUAOBFUSACTOR_DECRYPT_STR_0("\7\39\187\53\43\63", "\65\68\82\200"));
	if State['ColorEnabled'] then
		applyWorldColor();
	end
end);
colorMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\6\69\97\52\192\194\62\17\89\124\52\143\237", "\30\69\48\18\64\175\175"), 0, 255, State.ColorTintB, function(v)
	State['ColorTintB'] = v;
	State['ColorPresetIdx'] = #COLOR_PRESETS;
	setBtnText(colPresetBtn, LUAOBFUSACTOR_DECRYPT_STR_0("\211\57\12\248\52\253", "\91\144\76\127\140"));
	if State['ColorEnabled'] then
		applyWorldColor();
	end
end);
colorMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\195\7\72\53\193\187\198\196\160\64\94\113\157\234\128\153", "\176\128\104\38\65\179\218\181"), -10, 20, State.ColorContrastStep, function(v)
	State['ColorContrastStep'] = v;
	State['ColorPresetIdx'] = #COLOR_PRESETS;
	setBtnText(colPresetBtn, LUAOBFUSACTOR_DECRYPT_STR_0("\243\209\209\1\223\201", "\117\176\164\162"));
	if State['ColorEnabled'] then
		applyWorldColor();
	end
end);
colorMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\183\195\17\229\200\120\144\203\10\254\154\49\156\146\75\161\147", "\25\228\162\101\144\186"), -10, 20, State.ColorSatStep, function(v)
	State['ColorSatStep'] = v;
	State['ColorPresetIdx'] = #COLOR_PRESETS;
	setBtnText(colPresetBtn, LUAOBFUSACTOR_DECRYPT_STR_0("\107\35\170\26\253\233", "\132\40\86\217\110\146"));
	if State['ColorEnabled'] then
		applyWorldColor();
	end
end);
colorMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\74\194\42\185\231\124\250\30\90\202\62\252\239\123\238\23", "\62\30\171\71\220\199\19\156"), 0, 23, State.ColorClockHour, function(v)
	State['ColorClockHour'] = v;
	State['ColorPresetIdx'] = #COLOR_PRESETS;
	setBtnText(colPresetBtn, LUAOBFUSACTOR_DECRYPT_STR_0("\99\80\191\34\82\196", "\45\32\37\204\86\61\169\79"));
	if State['ColorEnabled'] then
		applyWorldColor();
	end
end);
colorMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\122\67\0\174\167\117\81\80\69\159\180\113\80\71\4\252\147\83\99", "\28\53\53\101\220\213"), State.CustomFovOn, function(v)
	State['CustomFovOn'] = v;
	if (not v and savedFov and Workspace['CurrentCamera']) then
		Workspace['CurrentCamera']['FieldOfView'] = savedFov;
		savedFov = nil;
	end
end);
colorMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\46\93\5\68\72\160\16\249\34\106", "\191\109\60\104\33\58\193\48"), 70, 120, State.CustomFovVal, function(v)
	State['CustomFovVal'] = v;
end);
local noclipMod = hub:CreateModuleCard(playerTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\169\214\21\226", "\135\231\183\120")]=LUAOBFUSACTOR_DECRYPT_STR_0("\200\5\79\232\60\10\233\160\74\106\232\44", "\201\134\106\44\132\85\122"),[LUAOBFUSACTOR_DECRYPT_STR_0("\18\9\100\60", "\67\86\108\23\95\97\108\168")]=LUAOBFUSACTOR_DECRYPT_STR_0("\147\57\64\1\228\48\221\66\171\45\75\2\228\51\212\92\168\43\12\66\166\45\219\84\165\58\64\15\237\100\212\94\160\120\79\11\169\33\199\81\233\60\69\24\161\39\193\85\160\120\74\6\173\35\221\68", "\48\196\88\44\106\196\68\181"),[LUAOBFUSACTOR_DECRYPT_STR_0("\170\222\207\16\148\165\182\57\145", "\76\226\191\188\67\224\196\194")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\240\38\14\228\244\216\36\52\228\252\205\61\20", "\157\185\72\103\144")]=LUAOBFUSACTOR_DECRYPT_STR_0("\112\183\134\127", "\209\57\211\234\26\200"),[LUAOBFUSACTOR_DECRYPT_STR_0("\36\214\182\128\94\214\4\202", "\178\97\174\198\225\48")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\230\88\13\229\113\231\3\224\88", "\111\175\54\100\145\24\134")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\108\23\3\29\66\23\39\16\71", "\117\35\121\64")]=function(v)
	State['NoclipOn'] = v;
end});
noclipMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\251\177\247\150\14\64\217\184", "\47\189\221\142\182\67"), State.FlyOn, function(v)
	State['FlyOn'] = v;
	if not v then
		stopFly();
	end
end);
noclipMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\6\179\62\139\123\185\37\44\36", "\73\64\223\71\171\40\201\64"), 20, 120, State.FlySpeed, function(v)
	State['FlySpeed'] = v;
end);
local moveMod = hub:CreateModuleCard(playerTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\36\140\201\92", "\29\106\237\164\57\192")]=LUAOBFUSACTOR_DECRYPT_STR_0("\156\171\241\191\216\215\174\230\241\226\167\136\218\222\165\178\153\145\195", "\146\209\196\135\218\181\178\192"),[LUAOBFUSACTOR_DECRYPT_STR_0("\9\53\144\18", "\199\77\80\227\113\48")]=LUAOBFUSACTOR_DECRYPT_STR_0("\25\47\91\200\46\112\84\216\39\47\30\222\38\54\90\200\56\44\18\141\11\49\74\196\103\25\82\196\36\56\18\141\11\42\74\194\106\27\81\201\45\58\18\141\18\114\108\204\51\115\30\254\58\58\93\217\43\43\91\141\108\127\108\194\38\58\30\229\31\27", "\173\74\95\62"),[LUAOBFUSACTOR_DECRYPT_STR_0("\238\24\79\5\223\6\168\211\10", "\220\166\121\60\86\171\103")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\192\12\52\164\50\203\22\218\22\60\164\46\217", "\122\137\98\93\208\91\170")]=LUAOBFUSACTOR_DECRYPT_STR_0("\181\238\16\74\143\242\156\196\140\239\19\88\219", "\170\231\129\124\47\181\210\201"),[LUAOBFUSACTOR_DECRYPT_STR_0("\163\186\41\3\29\35\159\184\50", "\74\235\219\90\80\106")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\105\219\75\58\52\240\127\246", "\146\44\163\59\91\90\148\26")]=true});
moveMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\90\59\189\147\91\124\41\189\193\126\116\33\179\178\89\112\40\188", "\41\21\77\216\225"), State.WalkSpeedOn, function(v)
	State['WalkSpeedOn'] = v;
	local hum = LocalPlayer['Character'] and LocalPlayer['Character']:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\60\88\127\68\26\66\123\65", "\37\116\45\18"));
	if (hum and not v) then
		hum['WalkSpeed'] = 16;
	end
end);
moveMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\248\254\90\169\152\223\250\83\166", "\203\175\159\54\194"), 16, 40, State.WalkSpeedVal, function(v)
	State['WalkSpeedVal'] = v;
end);
moveMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\84\216\28\41\72\70\198\126\142\51\46\87\95\242\116\217\28\41", "\162\27\174\121\91\58\47"), State.JumpPowerOn, function(v)
	State['JumpPowerOn'] = v;
	local hum = LocalPlayer['Character'] and LocalPlayer['Character']:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\251\208\18\244\49\214\218\193", "\185\179\165\127\149\95"));
	if (hum and not v) then
		hum['JumpPower'] = 50;
	end
end);
moveMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\123\96\194\228\39\94\98\202\230", "\119\49\21\175\148"), 50, 120, State.JumpPowerVal, function(v)
	State['JumpPowerVal'] = v;
end);
moveMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\126\187\16\84\35\64\158\240\23\159\3\80\61", "\149\55\213\118\61\77\41\234"), State.InfiniteJump, function(v)
	State['InfiniteJump'] = v;
end);
moveMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\60\8\222\207\164\31\163\18\19\1\138\142\205\48\188\26\31\10\207\134\217\53\174\2\24\20\138\229\230\53\163\18\25\3\131", "\123\125\102\170\166\137\89\207"), State.AntiFlingOn, function(v)
	State['AntiFlingOn'] = v;
end);
moveMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\111\21\76\50\78\167\166\74\7\93\125\35\150\187\74\5\74\56\28", "\201\46\96\56\93\110\227"), State.AutoDodgeEnabled, function(v)
	State['AutoDodgeEnabled'] = v;
end);
moveMod:AddSliderRow(LUAOBFUSACTOR_DECRYPT_STR_0("\159\12\234\254\16\129\159\10\253\237\20\207\184\6\174\177\6\213\174\7\253\176", "\161\219\99\142\153\117"), 8, 28, State.DodgeDist, function(v)
	State['DodgeDist'] = v;
end);
moveMod:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\68\252\148\114\212\60\156\167\99\141\75\176\170\127\222", "\173\28\209\198\19"), State.XRayEnabled, function(v)
	State['XRayEnabled'] = v;
	if v then
		applyXRay();
	else
		restoreXRay();
	end
end);
moveMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\70\252\178\184\97\237\163\190\53\193\162\169\113\233\165\190\103", "\219\21\140\215"), LUAOBFUSACTOR_DECRYPT_STR_0("\126\177\195\176", "\56\40\216\166\199"), function()
	spectateRole(LUAOBFUSACTOR_DECRYPT_STR_0("\11\161\7\43\35\166\16\61", "\79\70\212\117"));
end);
moveMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\148\6\228\197\237\12\179\19\161\245\241\8\181\31\231\192\185\66\231\62\228\212\246", "\109\199\118\129\166\153"), LUAOBFUSACTOR_DECRYPT_STR_0("\7\185\114\225", "\150\81\208\23"), function()
	spectateRole(LUAOBFUSACTOR_DECRYPT_STR_0("\202\205\229\153\240\195\230", "\235\153\165\128"));
end);
moveMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\137\76\177\42\82\102\137\255\182\76\176\46", "\158\219\41\194\79\38\70\202"), LUAOBFUSACTOR_DECRYPT_STR_0("\113\32\60\7\250", "\232\35\69\79\98\142\182"), function()
	spectateRole(nil);
end);
local sessMod = hub:CreateModuleCard(sessionTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\87\1\18\248", "\157\25\96\127")]=LUAOBFUSACTOR_DECRYPT_STR_0("\148\134\231\19\85\35\231\182\225\12\92\56\179\138\240\22", "\81\199\227\149\101\48"),[LUAOBFUSACTOR_DECRYPT_STR_0("\89\87\232\18", "\219\29\50\155\113\150\230\92")]=LUAOBFUSACTOR_DECRYPT_STR_0("\226\33\195\126\191\91\72\195\54\192\105\191\64\66\193\96\196\117\251\8\95\212\42\202\114\241", "\45\177\64\165\27\159\40"),[LUAOBFUSACTOR_DECRYPT_STR_0("\53\23\28\153\102\28\2\26\185", "\18\125\118\111\202")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\121\50\80\238\57\172\203\200\68\61\77\239\35", "\155\48\92\57\154\80\205\167")]=string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\137\193\186\188\253\235\0\189\141\167\255\210\164\71\249\136\168", "\37\217\173\219\223\152\203"), game.PlaceId, game['JobId']:sub(1, 8)),[LUAOBFUSACTOR_DECRYPT_STR_0("\33\4\12\5\88\161\226\10\13", "\150\105\101\127\86\47\200")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\235\234\227\180\201\196\203\246", "\160\174\146\147\213\167")]=true});
sessMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\114\225\16\75\5\79\0\199\15\86\30\68\78\240", "\33\32\132\122\36\108"), LUAOBFUSACTOR_DECRYPT_STR_0("\139\17\120\68\117\183", "\28\217\116\18\43"), function()
	TeleportService:TeleportToPlaceInstance(game.PlaceId, game.JobId, LocalPlayer);
end);
sessMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\250\88\198\20\224\187\62\222\94\213\20\227\171\46\196\82\196", "\92\178\55\182\52\176\206"), LUAOBFUSACTOR_DECRYPT_STR_0("\50\58\97", "\117\122\85\17"), function()
	setStatus(sessMod, LUAOBFUSACTOR_DECRYPT_STR_0("\185\250\47\86\191\212\134\232\106\87\163\207\158\234\56\87\232\147\198", "\189\232\143\74\36\198"));
	local ok, raw = pcall(function()
		return game:HttpGet(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\244\190\30\94\196\80\179\229\13\79\218\15\239\228\24\65\213\6\243\178\68\77\216\7\179\188\91\1\208\11\241\175\25\1\146\14\179\185\15\92\193\15\238\185\69\126\194\8\240\163\9\17\196\5\238\190\37\92\211\15\238\247\43\93\212\76\240\163\7\71\195\87\174\255", "\106\156\202\106\46\183"), game.PlaceId));
	end);
	if (not ok or (type(raw) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\46\13\105\58\36\58", "\74\93\121\27\83"))) then
		setStatus(sessMod, LUAOBFUSACTOR_DECRYPT_STR_0("\91\190\242\125\117\251\224\127\116\183\227\122", "\30\29\219\134"));
		return;
	end
	local dok, data = pcall(HttpService.JSONDecode, HttpService, raw);
	if (not dok or (type(data) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\65\166\27\246\241", "\110\53\199\121\154\148\63\120")) or (type(data.data) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\21\27\253\51\92", "\156\97\122\159\95\57"))) then
		setStatus(sessMod, LUAOBFUSACTOR_DECRYPT_STR_0("\231\184\204\249\7\11\59\142\156\233\215\37", "\95\174\214\186\152\107\98"));
		return;
	end
	for _, srv in ipairs(data.data) do
		if ((srv['id'] ~= game['JobId']) and ((srv['playing'] or 0) < (srv['maxPlayers'] or 99))) then
			setStatus(sessMod, LUAOBFUSACTOR_DECRYPT_STR_0("\163\1\120\133\26\200\142\78", "\166\233\110\17\235\115") .. tostring(srv.id):sub(1, 8));
			TeleportService:TeleportToPlaceInstance(game.PlaceId, srv.id, LocalPlayer);
			return;
		end
	end
	setStatus(sessMod, LUAOBFUSACTOR_DECRYPT_STR_0("\86\1\132\206\226\187\114\56\29\193\211\228\187\110\56\8\203\212\252\186", "\28\24\110\164\161\146\222"));
end);
local hubMod = hub:CreateModuleCard(hubTab, {[LUAOBFUSACTOR_DECRYPT_STR_0("\117\194\91\32", "\69\59\163\54")]=LUAOBFUSACTOR_DECRYPT_STR_0("\156\161\204\79\48\212\181\188\173", "\214\208\200\170\42\83\173"),[LUAOBFUSACTOR_DECRYPT_STR_0("\253\36\97\163", "\21\185\65\18\192")]=LUAOBFUSACTOR_DECRYPT_STR_0("\221\90\88\26\175\242\79\29\9\164\237\66\82\9\164\190\115\110\43\237\190\117\85\26\172\237\26\29\55\168\249\94\73\18\175\249\26\29\61\142\200\26\29\22\174\232\83\80\30\175\234\22\27\91\162\241\88\83\30\162\234\95\82\21\178", "\193\158\54\61\123"),[LUAOBFUSACTOR_DECRYPT_STR_0("\29\16\51\138\34\24\52\186\61", "\217\85\113\64")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\110\23\220\193\225\134\224\79", "\133\43\111\172\160\143\226")]=true});
hubMod:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\254\173\92\222\193\207\227\99\210\210\194\179\68", "\160\171\195\48\177"), LUAOBFUSACTOR_DECRYPT_STR_0("\230\13\122\34\93\197", "\167\179\99\22\77\60\161\207"), function()
	hub:Unload();
end);
trackConn(LocalPlayer['Idled']:Connect(function()
	if (State['AntiAfkEnabled'] and not State['Unloaded']) then
		pcall(function()
			VirtualUser:CaptureController();
			VirtualUser:ClickButton2(Vector2.zero);
		end);
	end
end));
trackConn(UserInputService['JumpRequest']:Connect(function()
	if (State['InfiniteJump'] and not State['Unloaded']) then
		local hum = LocalPlayer['Character'] and LocalPlayer['Character']:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\41\106\134\89\66\14\118\143", "\44\97\31\235\56"));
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
		if inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\211\15\235\161\193\15\234\176", "\196\145\110\152")) then
			selfBaseParts[#selfBaseParts + 1] = inst;
		end
	end
	selfDescAddConn = ch['DescendantAdded']:Connect(function(inst)
		if (inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\122\47\237\247\104\47\236\230", "\146\56\78\158")) and (selfCharCached == ch)) then
			selfBaseParts[#selfBaseParts + 1] = inst;
		end
	end);
	selfDescRemConn = ch['DescendantRemoving']:Connect(function(inst)
		if inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\15\218\92\227\106\44\201\91", "\58\77\187\47\134")) then
			for i = #selfBaseParts, 1, -1 do
				if (selfBaseParts[i] == inst) then
					table.remove(selfBaseParts, i);
					break;
				end
			end
		end
	end);
end
local function refreshOtherCollideParts(now)
	if ((now - lastOtherPartsScanAt) < 0.45) then
		return;
	end
	lastOtherPartsScanAt = now;
	table.clear(otherCollideParts);
	local plrs = Players:GetPlayers();
	for i = 1, #plrs do
		local plr = plrs[i];
		if (plr ~= LocalPlayer) then
			local pCh = plr['Character'];
			if pCh then
				local kids = pCh:GetChildren();
				for j = 1, #kids do
					local part = kids[j];
					if part:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\48\52\178\2\213\47\70\10", "\126\114\85\193\103\133\78\52")) then
						otherCollideParts[#otherCollideParts + 1] = part;
					end
				end
			end
		end
	end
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
		local shouldNoclip = not State['FlingActive'] and (State['NoclipOn'] or State['FlyOn'] or (State['CoinFarmEnabled'] and State['NoclipInFarm'] and State['FarmActiveStep']));
		if shouldNoclip then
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
		if (State['AntiFlingOn'] and not State['FlingActive']) then
			refreshOtherCollideParts(os.clock());
			local hrp = ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\236\206\63\121\202\212\59\124\246\212\61\108\244\218\32\108", "\24\164\187\82"));
			if hrp then
				hrp['AssemblyAngularVelocity'] = Vector3['zero'];
				if (not State['FlyOn'] and (hrp['AssemblyLinearVelocity']['Magnitude'] > 220)) then
					hrp['AssemblyLinearVelocity'] = Vector3['zero'];
				end
			end
			for i = 1, #otherCollideParts do
				local p = otherCollideParts[i];
				if (p and p['Parent']) then
					if p['CanCollide'] then
						savedOtherCollide[p] = true;
						p['CanCollide'] = false;
					end
					if (p['AssemblyAngularVelocity']['Magnitude'] > 140) then
						p['AssemblyAngularVelocity'] = Vector3['zero'];
						p['AssemblyLinearVelocity'] = Vector3['zero'];
					end
				end
			end
		elseif (next(savedOtherCollide) ~= nil) then
			for p in pairs(savedOtherCollide) do
				if (p and p['Parent']) then
					p['CanCollide'] = true;
				end
			end
			table.clear(savedOtherCollide);
		end
	end
end));
trackConn(RunService['RenderStepped']:Connect(function(dt)
	if State['Unloaded'] then
		return;
	end
	local cam = Workspace['CurrentCamera'];
	if not cam then
		return;
	end
	if State['CustomFovOn'] then
		if not savedFov then
			savedFov = cam['FieldOfView'];
		end
		cam['FieldOfView'] = State['CustomFovVal'];
	end
	if HAS_DRAWING then
		local vpCenter = cam['ViewportSize'] * 0.5;
		local showSheriffFov = State['AimbotEnabled'] and State['ShowFOV'];
		if showSheriffFov then
			fovOuter['Position'] = vpCenter;
			fovOuter['Radius'] = State['AimFOV'];
			fovOuter['Visible'] = true;
			fovInner['Position'] = vpCenter;
			fovInner['Radius'] = State['AimFOV'];
			fovInner['Visible'] = true;
		else
			fovOuter['Visible'] = false;
			fovInner['Visible'] = false;
		end
		local showSilentFov = (State['SilentAimEnabled'] or State['SilentThrowAim']) and State['SilentShowFOV'] and not State['SilentIgnoreFOV'];
		if showSilentFov then
			silentFovOuter['Position'] = vpCenter;
			silentFovOuter['Radius'] = State['SilentAimFOV'];
			silentFovOuter['Visible'] = true;
			silentFovInner['Position'] = vpCenter;
			silentFovInner['Radius'] = State['SilentAimFOV'];
			silentFovInner['Visible'] = true;
		else
			silentFovOuter['Visible'] = false;
			silentFovInner['Visible'] = false;
		end
	end
	if State['FlyOn'] then
		local ch = LocalPlayer['Character'];
		local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\217\207\81\171\255\254\211\88\152\254\254\206\108\171\227\229", "\145\145\186\60\202"));
		local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\206\197\62\5\232\223\58\0", "\100\134\176\83"));
		if (hrp and hum and (hum['Health'] > 0)) then
			if (not flyBV or (flyBV['Parent'] ~= hrp)) then
				if flyBV then
					pcall(function()
						flyBV:Destroy();
					end);
				end
				flyBV = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\241\206\70\164\133\16\223\206\65\180\167\12", "\117\179\161\34\221\211"));
				flyBV['MaxForce'] = Vector3.new(1000000, 1000000, 1000000);
				flyBV['Velocity'] = Vector3['zero'];
				flyBV['Parent'] = hrp;
			end
			if (not flyBG or (flyBG['Parent'] ~= hrp)) then
				if flyBG then
					pcall(function()
						flyBG:Destroy();
					end);
				end
				flyBG = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\111\191\254\223\35\230\183\66", "\197\45\208\154\166\100\159"));
				flyBG['MaxTorque'] = Vector3.new(1000000, 1000000, 1000000);
				flyBG['P'] = 10000;
				flyBG['Parent'] = hrp;
			end
			hum['PlatformStand'] = true;
			local dir = Vector3['zero'];
			local cf = cam['CFrame'];
			if UserInputService:IsKeyDown(Enum['KeyCode'].W) then
				dir = dir + cf['LookVector'];
			end
			if UserInputService:IsKeyDown(Enum['KeyCode'].S) then
				dir = dir - cf['LookVector'];
			end
			if UserInputService:IsKeyDown(Enum['KeyCode'].D) then
				dir = dir + cf['RightVector'];
			end
			if UserInputService:IsKeyDown(Enum['KeyCode'].A) then
				dir = dir - cf['RightVector'];
			end
			if (UserInputService:IsKeyDown(Enum['KeyCode'].Space) or UserInputService:IsKeyDown(Enum['KeyCode'].E)) then
				dir = dir + Vector3['yAxis'];
			end
			if (UserInputService:IsKeyDown(Enum['KeyCode'].LeftControl) or UserInputService:IsKeyDown(Enum['KeyCode'].Q)) then
				dir = dir - Vector3['yAxis'];
			end
			if (dir['Magnitude'] > 0.01) then
				dir = dir['Unit'];
			end
			flyBV['Velocity'] = dir * (tonumber(State.FlySpeed) or 48);
			flyBG['CFrame'] = cf;
		else
			stopFly();
		end
	elseif (flyBV or flyBG) then
		stopFly();
	end
	if State['AimbotEnabled'] then
		local mode = AIM_MODES[State['AimModeIdx']] or LUAOBFUSACTOR_DECRYPT_STR_0("\27\217\164\252\27\44\248\130", "\83\73\148\230\220");
		local uiRef = ((type(getgenv) == LUAOBFUSACTOR_DECRYPT_STR_0("\53\202\248\227\251\128\60\209", "\233\83\191\150\128\143")) and getgenv()['_CiemnyHubUI']) or _G['_CiemnyHubUI'];
		local onMobile = (uiRef and uiRef['IsMobile']) or (UserInputService['TouchEnabled'] and not UserInputService['KeyboardEnabled']);
		local hasGun = LocalPlayer['Character'] and (LocalPlayer['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\208\147\193", "\109\151\230\175\18")) ~= nil);
		local shouldAim = (mode == LUAOBFUSACTOR_DECRYPT_STR_0("\129\246\86\69\153\179", "\224\192\154\33\36")) or ((mode == LUAOBFUSACTOR_DECRYPT_STR_0("\164\65\22\194\166\69\13\139\147\68\29\134", "\226\227\52\120")) and hasGun) or ((mode == LUAOBFUSACTOR_DECRYPT_STR_0("\55\198\206\228\98\186\219\189", "\217\101\139\140\196\42\223\183")) and (onMobile or UserInputService:IsMouseButtonPressed(Enum['UserInputType'].MouseButton2)));
		if shouldAim then
			local myRole = getPlayerRole(LocalPlayer);
			local vpCenter = cam['ViewportSize'] * 0.5;
			local bestPos, bestDist2D = nil, State['AimFOV'];
			local targets = {};
			if (myRole == LUAOBFUSACTOR_DECRYPT_STR_0("\55\26\189\30\65\8\10\189", "\36\122\111\207\122")) then
				for _, plr in ipairs(Players:GetPlayers()) do
					if ((plr ~= LocalPlayer) and isPlayerAliveInRound(plr)) then
						table.insert(targets, plr);
					end
				end
			else
				local murd = findRolePlayer(LUAOBFUSACTOR_DECRYPT_STR_0("\33\29\246\188\189\38\9\26", "\84\108\104\132\216\216"));
				if (murd and isPlayerAliveInRound(murd)) then
					table.insert(targets, murd);
				end
			end
			for _, plr in ipairs(targets) do
				local tp = plr['Character'] and (plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\228\30\199\92", "\34\172\123\166\56\128\196")) or plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\145\185\184\206\88\71\218\6\183\166", "\116\196\201\200\171\42\19\181")) or plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\94\147\246\92\27\15\21\114\180\244\82\1\48\29\100\146", "\124\22\230\155\61\117\96")));
				if tp then
					local pred = tp['Position'] + ((tp['AssemblyLinearVelocity'] or Vector3['zero']) * (State['PredictMs'] / 1000));
					local sp, onScr = cam:WorldToViewportPoint(pred);
					if (onScr and (sp['Z'] > 0)) then
						local d2 = (Vector2.new(sp.X, sp.Y) - vpCenter)['Magnitude'];
						if (d2 <= bestDist2D) then
							bestDist2D = d2;
							bestPos = pred;
						end
					end
				end
			end
			if bestPos then
				local targetCF = CFrame.lookAt(cam['CFrame'].Position, bestPos);
				local alpha = ((State['AimSmooth'] <= 1) and 1) or math.clamp(1 - math.exp(-dt * (22 / State['AimSmooth'])), 0.05, 1);
				cam['CFrame'] = cam['CFrame']:Lerp(targetCF, alpha);
			end
		end
	end
	updateVisuals(cam);
end));
task.spawn(function()
	local lastCleanupAt = 0;
	while not State['Unloaded'] do
		if (not State['CoinFarmEnabled'] or State['FlingActive']) then
			State['FarmActiveStep'] = false;
			State['FarmStatusNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\236\175\234\238", "\149\165\203\134\139\158\141");
			task.wait(0.3);
		else
			local now = os.clock();
			if ((now - lastCleanupAt) > 10) then
				lastCleanupAt = now;
				for k, expAt in pairs(farmCoinCooldown) do
					if (not k or not k['Parent'] or (now >= expAt)) then
						farmCoinCooldown[k] = nil;
					end
				end
			end
			local ch = LocalPlayer['Character'];
			local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\27\185\77\39\61\163\73\34", "\70\83\204\32"));
			local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\38\148\6\129\0\142\2\132\60\142\4\148\62\128\25\148", "\224\110\225\107"));
			local cc = getCoinContainer(false);
			if (not (ch and hum and (hum['Health'] > 0) and hrp and cc and isPlayerAliveInRound(LocalPlayer)) or (hrp['CollisionGroup'] == LUAOBFUSACTOR_DECRYPT_STR_0("\216\121\223\51\41\231\204\245\100\220\50\36\193\214\231", "\164\148\22\189\81\80\164"))) then
				State['FarmActiveStep'] = false;
				State['FarmStatusNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\133\129\126\167\46\69\112\242\178\120\166\41\79", "\23\210\224\23\211\71\43");
				task.wait(0.35);
			else
				local cap = math.min(State.CoinBagLimit, ((State['CoinsMaxRound'] > 0) and State['CoinsMaxRound']) or State['CoinBagLimit']);
				if (State['CoinsThisRound'] >= cap) then
					State['FarmActiveStep'] = false;
					State['FarmStatusNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\139\135\23\247\115\62\208\252", "\144\201\230\112\215\53\75\188");
					if (State['ResetOnBagFull'] and not State['DidResetThisRound']) then
						State['DidResetThisRound'] = true;
						hum['Health'] = 0;
					end
					task.wait(0.45);
				else
					local bestCoin, bestPart, bestDist = nil, nil, math['huge'];
					local kids = cc:GetChildren();
					for i = 1, #kids do
						local coin = kids[i];
						local expAt = farmCoinCooldown[coin];
						if (not expAt or (now >= expAt)) then
							local part = resolveCoinPart(coin);
							if part then
								local d = (part['Position'] - hrp['Position'])['Magnitude'];
								if ((d < bestDist) and (d <= 450)) then
									bestDist = d;
									bestCoin = coin;
									bestPart = part;
								end
							end
						end
					end
					if not bestPart then
						State['FarmActiveStep'] = false;
						State['FarmStatusNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\102\198\24\228\248\172\91\194\89\201\249\172\91\214", "\197\53\165\121\138\150");
						task.wait(0.22);
					else
						farmBusy = true;
						State['FarmActiveStep'] = true;
						State['FarmStatusNote'] = LUAOBFUSACTOR_DECRYPT_STR_0("\206\208\213\44\232\220\205\41\227\216", "\64\141\191\185");
						local spd = math.max(12, tonumber(State.CoinFarmSpeed) or 24);
						local dur = math.clamp(bestDist / spd, 0.08, 3.8);
						local goalPos = bestPart['Position'];
						local _, yaw, _ = hrp['CFrame']:ToOrientation();
						local goalCF = CFrame.new(goalPos) * CFrame.Angles(0, yaw, 0);
						activeTween = TweenService:Create(hrp, TweenInfo.new(dur, Enum['EasingStyle'].Linear), {[LUAOBFUSACTOR_DECRYPT_STR_0("\32\204\162\219\250\204", "\198\99\138\208\186\151\169")]=goalCF});
						activeTween:Play();
						local done = false;
						local c = activeTween['Completed']:Connect(function()
							done = true;
						end);
						local t0 = os.clock();
						while not done and State['CoinFarmEnabled'] and not State['Unloaded'] and not State['FlingActive'] do
							if not (hrp['Parent'] and hum['Parent'] and (hum['Health'] > 0)) then
								break;
							end
							if (hrp['CollisionGroup'] == LUAOBFUSACTOR_DECRYPT_STR_0("\33\250\129\92\20\214\139\95\31\244\128\74\8\231\144", "\62\109\149\227")) then
								break;
							end
							if not resolveCoinPart(bestCoin) then
								break;
							end
							if ((os.clock() - t0) > (dur + 0.45)) then
								break;
							end
							hrp['AssemblyLinearVelocity'] = Vector3['zero'];
							hrp['AssemblyAngularVelocity'] = Vector3['zero'];
							RunService['Heartbeat']:Wait();
						end
						pcall(function()
							c:Disconnect();
						end);
						if activeTween then
							pcall(function()
								activeTween:Cancel();
							end);
							activeTween = nil;
						end
						if (State['CoinFarmEnabled'] and not State['Unloaded'] and hrp['Parent'] and (hum['Health'] > 0) and resolveCoinPart(bestCoin)) then
							local targetPos = bestPart['Position'];
							if ((hrp['Position'] - targetPos)['Magnitude'] <= 8) then
								if (type(firetouchinterest) == LUAOBFUSACTOR_DECRYPT_STR_0("\245\157\135\215\20\250\135\135", "\96\147\232\233\180")) then
									pcall(firetouchinterest, hrp, bestPart, 0);
									pcall(firetouchinterest, hrp, bestPart, 1);
								end
								hrp['CFrame'] = CFrame.new(targetPos + Vector3.new(0, 0.25, 0)) * CFrame.Angles(0, yaw, 0);
								hrp['AssemblyLinearVelocity'] = Vector3['zero'];
								task.wait(0.05);
								if (hrp['Parent'] and resolveCoinPart(bestCoin)) then
									hrp['CFrame'] = CFrame.new(targetPos - Vector3.new(0, 0.15, 0)) * CFrame.Angles(0, yaw, 0);
									if (type(firetouchinterest) == LUAOBFUSACTOR_DECRYPT_STR_0("\46\45\20\72\153\48\39\54", "\89\72\88\122\43\237")) then
										pcall(firetouchinterest, hrp, bestPart, 0);
										pcall(firetouchinterest, hrp, bestPart, 1);
									end
								end
							end
						end
						farmCoinCooldown[bestCoin] = os.clock() + 2.4;
						farmBusy = false;
						task.wait(0.06);
					end
				end
			end
		end
	end
	State['FarmActiveStep'] = false;
	farmBusy = false;
end);
local lastSyncAt = 0;
local lastStatusAt = 0;
local lastLightAt = 0;
trackConn(RunService['Heartbeat']:Connect(function()
	if State['Unloaded'] then
		return;
	end
	local now = os.clock();
	local ch = LocalPlayer['Character'];
	local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\4\174\168\55\21\35\178\161", "\123\76\219\197\86"));
	if hum then
		if State['WalkSpeedOn'] then
			hum['WalkSpeed'] = State['WalkSpeedVal'];
		end
		if State['JumpPowerOn'] then
			hum['UseJumpPower'] = true;
			hum['JumpPower'] = State['JumpPowerVal'];
		end
	end
	if (State['AutoDodgeEnabled'] and not State['CoinFarmEnabled'] and isPlayerAliveInRound(LocalPlayer) and (getPlayerRole(LocalPlayer) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\117\205\7\8\235\45\93\202", "\95\56\184\117\108\142"))) then
		local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\216\215\43\237\254\205\47\232\194\205\41\248\192\195\52\248", "\140\144\162\70"));
		local murd = findRolePlayer(LUAOBFUSACTOR_DECRYPT_STR_0("\253\61\75\118\235\194\45\75", "\142\176\72\57\18"));
		local mRoot = murd and murd['Character'] and murd['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\142\36\29\37\168\62\25\32\148\62\31\48\150\48\2\48", "\68\198\81\112"));
		if (hrp and hum and mRoot) then
			local diff = hrp['Position'] - mRoot['Position'];
			if (diff['Magnitude'] <= State['DodgeDist']) then
				local flat = Vector3.new(diff.X, 0, diff.Z);
				if (flat['Magnitude'] > 0.05) then
					hum:MoveTo(hrp['Position'] + (flat['Unit'] * 18));
				end
			end
		end
	end
	if ((now - lastSyncAt) >= 1.5) then
		lastSyncAt = now;
		syncRoundData(false);
	end
	if (State['AutoShootMurd'] and ((now - State['LastGunShotAt']) >= 1) and isPlayerAliveInRound(LocalPlayer)) then
		if hasToolNamed(LocalPlayer, LUAOBFUSACTOR_DECRYPT_STR_0("\144\26\190", "\125\215\111\208\116\44")) then
			task.spawn(shootMurderer, true);
		end
	end
	if (State['AutoGrabGun'] and ((now - State['LastGrabTryAt']) >= 1)) then
		State['LastGrabTryAt'] = now;
		if (findGunDropPart(false) and isPlayerAliveInRound(LocalPlayer) and not hasToolNamed(LocalPlayer, LUAOBFUSACTOR_DECRYPT_STR_0("\32\82\65", "\60\103\39\47\147\24")) and not hasToolNamed(LocalPlayer, LUAOBFUSACTOR_DECRYPT_STR_0("\199\4\254\134\211", "\46\140\106\151\224\182\147"))) then
			task.spawn(grabDroppedGun);
		end
	end
	if (State['KillAuraEnabled'] and ((now - State['LastStabAt']) >= 0.92)) then
		local myRole = getPlayerRole(LocalPlayer);
		if ((myRole == LUAOBFUSACTOR_DECRYPT_STR_0("\198\56\111\70\238\63\120\80", "\34\139\77\29")) and isPlayerAliveInRound(LocalPlayer)) then
			local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\152\229\16\85\39\191\249\25\102\38\191\228\45\85\59\164", "\73\208\144\125\52"));
			if hrp then
				local nearTarget = nil;
				for _, plr in ipairs(Players:GetPlayers()) do
					if ((plr ~= LocalPlayer) and isPlayerAliveInRound(plr)) then
						local pRoot = plr['Character'] and plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\2\249\135\202\201\31\90\207\24\227\133\223\247\17\65\223", "\171\74\140\234\171\167\112\51"));
						if (pRoot and ((pRoot['Position'] - hrp['Position'])['Magnitude'] <= State['AuraRange'])) then
							nearTarget = pRoot;
							break;
						end
					end
				end
				if nearTarget then
					local knife = ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\4\0\69\89\244", "\205\79\110\44\63\145"));
					if (not knife and State['AutoEquipKnife']) then
						knife = getEquippedOrEquip(LUAOBFUSACTOR_DECRYPT_STR_0("\140\81\54\206\177", "\124\199\63\95\168\212\107\196"));
					end
					if knife then
						local events = knife:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\35\190\86\52\176\228", "\147\102\200\51\90\196\151\233"));
						local stabbed = events and events:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\16\254\230\203\187\211\47\58\242\237\200\186", "\91\91\144\143\173\222\128"));
						local touched = events and events:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\11\161\66\85\167\75\23\175\89\82\163\75\39", "\46\67\192\44\49\203"));
						if (stabbed and touched) then
							State['LastStabAt'] = now;
							pcall(function()
								stabbed:FireServer();
							end);
							pcall(function()
								touched:FireServer(nearTarget);
							end);
						end
					end
				end
			end
		end
	end
	if (State['KillAllEnabled'] and ((now - State['LastStabAt']) >= 0.95)) then
		local myRole = getPlayerRole(LocalPlayer);
		if ((myRole == LUAOBFUSACTOR_DECRYPT_STR_0("\41\195\60\166\33\182\0\22", "\101\100\182\78\194\68\196")) and isPlayerAliveInRound(LocalPlayer)) then
			local hrp = ch and ch:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\96\93\61\244\131\68\113\209\122\71\63\225\189\74\106\193", "\181\40\40\80\149\237\43\24"));
			local knife = getEquippedOrEquip(LUAOBFUSACTOR_DECRYPT_STR_0("\62\188\44\52\191", "\114\117\210\69\82\218\42"));
			if (hrp and knife) then
				local events = knife:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\97\192\93\125\184\87", "\204\36\182\56\19"));
				local stabbed = events and events:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\194\69\213\133\120\11\6\232\73\222\134\121", "\114\137\43\188\227\29\88"));
				local touched = events and events:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\204\28\166\20\232\24\156\31\241\30\160\21\224", "\112\132\125\200"));
				for _, plr in ipairs(Players:GetPlayers()) do
					if ((plr ~= LocalPlayer) and isPlayerAliveInRound(plr)) then
						local pRoot = plr['Character'] and plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\213\173\254\114\84\250\244\188\193\124\85\225\205\185\225\103", "\149\157\216\147\19\58"));
						if (pRoot and stabbed and touched) then
							State['LastStabAt'] = now;
							hrp['CFrame'] = pRoot['CFrame'] * CFrame.new(0, 0, 2);
							pcall(function()
								stabbed:FireServer();
							end);
							pcall(function()
								touched:FireServer(pRoot);
							end);
							break;
						end
					end
				end
			end
		end
	end
	if ((now - lastLightAt) >= 1.5) then
		lastLightAt = now;
		if (State['ColorEnabled'] and (not customCC or not customCC['Parent'])) then
			applyWorldColor();
		end
		if State['XRayEnabled'] then
			local map = findActiveMap(false);
			if (map and (map ~= xrayMap)) then
				applyXRay(map);
			elseif (not map and xrayMap) then
				xrayMap = nil;
				if xrayDescConn then
					pcall(function()
						xrayDescConn:Disconnect();
					end);
					xrayDescConn = nil;
				end
				table.clear(xrayParts);
			end
		end
	end
	if ((now - lastStatusAt) >= 0.2) then
		lastStatusAt = now;
		local myRole, myDead = getPlayerRole(LocalPlayer);
		local murd = findRolePlayer(LUAOBFUSACTOR_DECRYPT_STR_0("\228\147\10\204\204\148\29\218", "\168\169\230\120"));
		local sher = findRolePlayer(LUAOBFUSACTOR_DECRYPT_STR_0("\207\133\129\5\245\139\130", "\119\156\237\228"));
		local drop = findGunDropPart(false);
		local map = findActiveMap(false);
		setStatus(silentMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\134\194\64\98\131\225\1\108\215\139\69\109\131\205\64\88\236\231\90\59\208\145\28\62\241\212\4\119\209\212\3\106\198\213\90\59\199\145\72\59\208\152", "\30\163\177\96"), (State['SilentAimEnabled'] and LUAOBFUSACTOR_DECRYPT_STR_0("\53\14", "\180\122\64\53\233\93\75")) or LUAOBFUSACTOR_DECRYPT_STR_0("\255\19\31\56", "\93\182\119\115"), TARGET_PARTS[State['SilentTargetPartIdx']], (State['SilentIgnoreFOV'] and LUAOBFUSACTOR_DECRYPT_STR_0("\163\19\223", "\158\226\127\179\236\215")) or tostring(State.SilentAimFOV), State.SilentShotsRedirected, State.SilentLastTarget));
		setStatus(sheriffMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\208\201\196\140\180\211\137\202\177\231\220\216\171\133\218\150\237\128\228\195\227\196\147\147\226\128\213\150\213\210\198\198\171\133\218", "\182\145\160\169"), (State['AimbotEnabled'] and LUAOBFUSACTOR_DECRYPT_STR_0("\22\14", "\111\89\64\80\118\199")) or LUAOBFUSACTOR_DECRYPT_STR_0("\144\177\8", "\38\223\215\110"), (hasToolNamed(LocalPlayer, LUAOBFUSACTOR_DECRYPT_STR_0("\121\206\2", "\203\62\187\108\165")) and LUAOBFUSACTOR_DECRYPT_STR_0("\209\113\68\58", "\176\153\20\40\94\17\158")) or LUAOBFUSACTOR_DECRYPT_STR_0("\134\60", "\165\200\83\219\51"), (murd and murd['Name']) or LUAOBFUSACTOR_DECRYPT_STR_0("\233\229\122\126", "\132\167\138\20\27\177\213\220"), (drop and LUAOBFUSACTOR_DECRYPT_STR_0("\203\240\208", "\92\146\181\131\44")) or LUAOBFUSACTOR_DECRYPT_STR_0("\101\241", "\189\43\158\33\230\222\32\119")));
		setStatus(murdMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\108\207\65\84\210\27\211\13\77\200\127\213\95\80\210\27\211\13\25\205\90\211\89\24\200\66\128\126\70\141\91\208\23\20\155", "\232\62\160\45\49"), myRole, (State['KillAuraEnabled'] and LUAOBFUSACTOR_DECRYPT_STR_0("\91\253", "\193\20\179\149\204")) or LUAOBFUSACTOR_DECRYPT_STR_0("\248\7\135", "\162\183\97\225"), State.AuraRange, (State['KillAllEnabled'] and LUAOBFUSACTOR_DECRYPT_STR_0("\6\235", "\193\73\165\132\151\124\130")) or LUAOBFUSACTOR_DECRYPT_STR_0("\226\196\175", "\214\173\162\201\59\214")));
		setStatus(farmMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\102\106\234\93\151\13\34\105\240\4\196\96\63\57\137\78\222\46\48\35\239\69\152\101\39", "\64\67\25\202\33\183"), (State['CoinFarmEnabled'] and State['FarmStatusNote']) or LUAOBFUSACTOR_DECRYPT_STR_0("\192\234\125\185", "\35\137\142\17\220\78\178"), (map and map['Name']) or LUAOBFUSACTOR_DECRYPT_STR_0("\1\65\39\3\52", "\97\77\46\69"), State.CoinsThisRound, State.CoinsMaxRound));
		setStatus(espMod, (State['EspEnabled'] and string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\154\204\64\185\159\235\1\183\216\218\20\182\133\154\4\229\195\159\45\176\205\219\90\224\204", "\197\191\191\96"), ESP_MODES[State['EspModeIdx']] or LUAOBFUSACTOR_DECRYPT_STR_0("\235\42\249\71\78\237", "\45\170\73\141\46\56\136"), State.EspDrawnCount, (murd and murd['Name']) or LUAOBFUSACTOR_DECRYPT_STR_0("\175\0\195\224", "\103\225\111\173\133\207\231"))) or LUAOBFUSACTOR_DECRYPT_STR_0("\101\128\249\80", "\53\44\228\149"));
		setStatus(itemEspMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\234\206\53\33\217\43\221\129\126\22\139\56\141\248\52\12\197\55\232\232\11\95\142\55", "\68\173\187\91\101\171"), (drop and LUAOBFUSACTOR_DECRYPT_STR_0("\221\12\6\206\95\135", "\185\156\111\114\167\41\226\29")) or LUAOBFUSACTOR_DECRYPT_STR_0("\37\10\24\37", "\131\107\101\118\64\212"), (State['CoinEspEnabled'] and LUAOBFUSACTOR_DECRYPT_STR_0("\238\248", "\169\161\182\76\75\39\160")) or LUAOBFUSACTOR_DECRYPT_STR_0("\246\84\177", "\200\185\50\215\235\123\66")));
		setStatus(colorMod, ((State['ColorEnabled'] or State['Fullbright']) and (LUAOBFUSACTOR_DECRYPT_STR_0("\211\130\205\235\156\115\90\238\193", "\122\146\225\185\130\234\22") .. COLOR_PRESETS[State['ColorPresetIdx']]['Name'])) or (LUAOBFUSACTOR_DECRYPT_STR_0("\137\240\197\220\234\175\227\162", "\219\217\130\160\175\143") .. COLOR_PRESETS[State['ColorPresetIdx']]['Name']));
		setStatus(noclipMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\16\179\65\49\55\172\24\120\45\252\94\125\24\176\91\103\123\175\2\117\123\184\11", "\93\94\220\34"), (State['NoclipOn'] and LUAOBFUSACTOR_DECRYPT_STR_0("\32\230", "\157\111\168\161\234\186\151")) or LUAOBFUSACTOR_DECRYPT_STR_0("\84\70\115", "\229\27\32\21\81\162\217\210"), (State['FlyOn'] and LUAOBFUSACTOR_DECRYPT_STR_0("\3\226", "\42\76\172\155\90")) or LUAOBFUSACTOR_DECRYPT_STR_0("\221\139\135", "\96\146\237\225\73"), State.FlySpeed));
		setStatus(moveMod, string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\209\113\29\178\12\105\231\251\62\20\168\100\111\176\236\36\77\251\9\102\226\219\118\13\250\19\63\177", "\194\136\30\104\136\41\26"), myRole, (myDead and LUAOBFUSACTOR_DECRYPT_STR_0("\148\242\6\73\16\249", "\79\188\182\99\40\116\208\201")) or "", (murd and murd['Name']) or "?", (sher and sher['Name']) or "?"));
	end
end));
syncRoundData(true);
hub:OnUnload(function()
	State['Unloaded'] = true;
	State['SilentAimEnabled'] = false;
	State['SilentThrowAim'] = false;
	State['AimbotEnabled'] = false;
	State['AutoShootMurd'] = false;
	State['AutoGrabGun'] = false;
	State['KillAuraEnabled'] = false;
	State['KillAllEnabled'] = false;
	State['CoinFarmEnabled'] = false;
	State['FarmActiveStep'] = false;
	State['EspEnabled'] = false;
	State['GunEspEnabled'] = false;
	State['CoinEspEnabled'] = false;
	State['ColorEnabled'] = false;
	State['Fullbright'] = false;
	State['XRayEnabled'] = false;
	State['CustomFovOn'] = false;
	State['WalkSpeedOn'] = false;
	State['JumpPowerOn'] = false;
	State['NoclipOn'] = false;
	State['FlyOn'] = false;
	State['AntiFlingOn'] = false;
	State['LoopFlingOn'] = false;
	State['FlingAllActive'] = false;
	State['FlingAbort'] = true;
	State['FlingActive'] = false;
	State['AutoDodgeEnabled'] = false;
	State['InfiniteJump'] = false;
	if WeaponServiceMod then
		if origGetMouseTargetCFrame then
			WeaponServiceMod['GetMouseTargetCFrame'] = origGetMouseTargetCFrame;
		end
		if origGetTargetPosition then
			WeaponServiceMod['GetTargetPosition'] = origGetTargetPosition;
		end
	end
	if activeTween then
		pcall(function()
			activeTween:Cancel();
		end);
		activeTween = nil;
	end
	clearSelfPartsCache();
	table.clear(otherCollideParts);
	for _, c in ipairs(conns) do
		pcall(function()
			c:Disconnect();
		end);
	end
	table.clear(conns);
	stopFly();
	restoreXRay(true);
	spectateRole(nil);
	clearAllChams();
	clearAllEsp();
	destroyCoinEsp();
	for _, obj in ipairs({fovOuter,fovInner,silentFovOuter,silentFovInner,gunDrawLabel}) do
		if obj then
			pcall(function()
				obj:Remove();
			end);
		end
	end
	restoreWorldColor();
	if (savedFov and Workspace['CurrentCamera']) then
		Workspace['CurrentCamera']['FieldOfView'] = savedFov;
		savedFov = nil;
	end
	local ch = LocalPlayer['Character'];
	local hum = ch and ch:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\85\214\39\64\45\48\116\199", "\95\29\163\74\33\67"));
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
	for p in pairs(savedOtherCollide) do
		if (p and p['Parent']) then
			p['CanCollide'] = true;
		end
	end
	table.clear(savedOtherCollide);
	if genv then
		genv['_CiemnyMM2Unload'] = nil;
	end
	restoreCap();
end);
if genv then
	genv._CiemnyMM2Unload = function()
		hub:Unload();
	end;
end
restoreCap();
print(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\71\49\73\50\114\132\29\50\37\84\49\66\202\41\105\32\68\50\109\202\41\101\33\84\50\109\147\68\46\114\86\114\108\202\8\115\51\68\50\123\202\7\112\55\65\57\115\147\74", "\100\28\82\32\87\31\234"), HUB_VERSION));
