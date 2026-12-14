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
local Services = {[LUAOBFUSACTOR_DECRYPT_STR_0("\225\207\218\60\227\169\212", "\126\177\163\187\69\134\219\167")]=game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\19\193\43\220\249\49\222", "\156\67\173\74\165")),[LUAOBFUSACTOR_DECRYPT_STR_0("\6\162\71\37\185\52\80\61\180\76", "\38\84\215\41\118\220\70")]=game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\98\3\44\33\251\66\0\43\17\251", "\158\48\118\66\114")),[LUAOBFUSACTOR_DECRYPT_STR_0("\156\43\2\61\96\181\250\168\33", "\155\203\68\112\86\19\197")]=game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\113\210\36\247\83\104\228\251\67", "\152\38\189\86\156\32\24\133")),[LUAOBFUSACTOR_DECRYPT_STR_0("\206\82\183\74\245\84\166\82\249\83\148\82\243\69\166\65\249", "\38\156\55\199")]=game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\154\120\108\36\26\119\251\87\173\121\79\60\28\102\251\68\173", "\35\200\29\28\72\115\20\154")),[LUAOBFUSACTOR_DECRYPT_STR_0("\44\172\212\205\164\34\36\12\171\226\218\159\58\61\26\186", "\84\121\223\177\191\237\76")]=game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\142\69\204\178\19\94\32\212\175\101\204\178\44\89\51\196", "\161\219\54\169\192\90\48\80")),[LUAOBFUSACTOR_DECRYPT_STR_0("\106\77\18\32\110\87\9", "\69\41\34\96")]=game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\159\204\197\15\37\62\181", "\75\220\163\183\106\98")),[LUAOBFUSACTOR_DECRYPT_STR_0("\52\179\153\35\204\3\182\190\36\220\16", "\185\98\218\235\87")]=nil};
pcall(function()
	Services['VirtualUser'] = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\253\53\53\242\203\171\199\9\52\227\204", "\202\171\92\71\134\190"));
end);
local LocalPlayer = Services['Players']['LocalPlayer'];
if not LocalPlayer then
	return;
end
local CONFIG = {[LUAOBFUSACTOR_DECRYPT_STR_0("\25\205\45\139\44\232\40", "\232\73\161\76")]=87702110422798,[LUAOBFUSACTOR_DECRYPT_STR_0("\137\220\82\82\60\186\202\71", "\126\219\185\34\61")]=LUAOBFUSACTOR_DECRYPT_STR_0("\4\218\74\98\109\45\188\168\30\207\73\60\121\126\231\239\25\204\75\97\123\101\240\232\2\218\91\124\106\57\240\232\1\129\93\123\123\122\253\254\27\218\88\61\125\126\246\234\2\215\19\118\119\100\231\168\1\207\87\124\49", "\135\108\174\62\18\30\23\147"),[LUAOBFUSACTOR_DECRYPT_STR_0("\145\251\37\222\22\170\10", "\167\214\137\74\171\120\206\83")]=36836.57,[LUAOBFUSACTOR_DECRYPT_STR_0("\184\241\52\88\213\174\133\200", "\199\235\144\82\61\152")]=60,[LUAOBFUSACTOR_DECRYPT_STR_0("\61\25\183\46\42\31\183\17", "\75\103\118\217")]=-63,[LUAOBFUSACTOR_DECRYPT_STR_0("\253\91\126\17\148\31\223\110", "\126\167\52\16\116\217")]=87,[LUAOBFUSACTOR_DECRYPT_STR_0("\251\47\38\133\135\13\243\216\22", "\156\168\78\64\224\212\121")]=66,[LUAOBFUSACTOR_DECRYPT_STR_0("\42\225\171\221\19\235\183\234\8\234\162\203\53\239\161\199\18\253", "\174\103\142\197")]=26,[LUAOBFUSACTOR_DECRYPT_STR_0("\123\39\81\43\49\91\234\117\32\94\43\44\80\255\100\41\91\49\48\77", "\152\54\72\63\88\69\62")]=42,[LUAOBFUSACTOR_DECRYPT_STR_0("\231\199\239\82\253\202\250\89\198\210\239\80", "\60\180\164\142")]=0.2,[LUAOBFUSACTOR_DECRYPT_STR_0("\117\95\29\5\40\226\2\113\74\0\36\52", "\114\56\62\101\73\71\141")]=150,[LUAOBFUSACTOR_DECRYPT_STR_0("\138\232\201\205\172\240\244\214\188\236\201", "\164\216\137\187")]={[LUAOBFUSACTOR_DECRYPT_STR_0("\241\233\60\191\169\240", "\107\178\134\81\210\198\158")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\13\0\129\201\167\53\1\140", "\202\88\110\226\166")]=2,[LUAOBFUSACTOR_DECRYPT_STR_0("\241\14\144\242", "\170\163\111\226\151")]=3,[LUAOBFUSACTOR_DECRYPT_STR_0("\52\32\187\59", "\73\113\80\210\88\46\87")]=4,[LUAOBFUSACTOR_DECRYPT_STR_0("\173\41\202\23\233\133\45\223\11", "\135\225\76\173\114")]=5,[LUAOBFUSACTOR_DECRYPT_STR_0("\55\244\172\184\165\190", "\199\122\141\216\208\204\221")]=6,[LUAOBFUSACTOR_DECRYPT_STR_0("\137\212\6\249\118\243", "\150\205\189\112\144\24")]=7,[LUAOBFUSACTOR_DECRYPT_STR_0("\6\139\172\65\13\139", "\112\69\228\223\44\100\232\113")]=8,[LUAOBFUSACTOR_DECRYPT_STR_0("\241\11\2\193\184\125\138", "\230\180\127\103\179\214\28")]=9,[LUAOBFUSACTOR_DECRYPT_STR_0("\191\0\92\84\225\85", "\128\236\101\63\38\132\33")]=10},[LUAOBFUSACTOR_DECRYPT_STR_0("\158\168\3\77\162\242\225\173\164\20\87", "\175\204\201\113\36\214\139")]={LUAOBFUSACTOR_DECRYPT_STR_0("\100\195\56\209\11\73", "\100\39\172\85\188"),LUAOBFUSACTOR_DECRYPT_STR_0("\152\118\186\143\62\160\119\183", "\83\205\24\217\224"),LUAOBFUSACTOR_DECRYPT_STR_0("\212\196\223\56", "\93\134\165\173"),LUAOBFUSACTOR_DECRYPT_STR_0("\155\226\200\193", "\30\222\146\161\162\90\174\210"),LUAOBFUSACTOR_DECRYPT_STR_0("\201\75\119\15\235\74\113\24\252", "\106\133\46\16"),LUAOBFUSACTOR_DECRYPT_STR_0("\117\57\103\244\83\67", "\32\56\64\19\156\58"),LUAOBFUSACTOR_DECRYPT_STR_0("\126\193\243\95\84\247", "\224\58\168\133\54\58\146"),LUAOBFUSACTOR_DECRYPT_STR_0("\122\89\88\240\124\133", "\107\57\54\43\157\21\230\231"),LUAOBFUSACTOR_DECRYPT_STR_0("\254\159\20\231\183\221\195", "\175\187\235\113\149\217\188"),LUAOBFUSACTOR_DECRYPT_STR_0("\15\170\130\94\230\109", "\24\92\207\225\44\131\25")}};
local function loadCoreUI()
	local env = (getgenv and getgenv()) or _G;
	local existing = env and env['CiemnyHubUI'];
	if ((type(existing) == LUAOBFUSACTOR_DECRYPT_STR_0("\95\210\186\64\30", "\29\43\179\216\44\123")) and existing['CreateHub']) then
		return existing;
	end
	local ok, src = pcall(function()
		return game:HttpGet(CONFIG['RepoBase'] .. LUAOBFUSACTOR_DECRYPT_STR_0("\190\214\50\73\242\204\41\2\177\204\33", "\44\221\185\64"), true);
	end);
	if (not ok or (type(src) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\18\243\90\86\125\6", "\19\97\135\40\63"))) then
		return nil;
	end
	local fn = loadstring(src);
	if (type(fn) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\168\73\61\56\59\56\161\82", "\81\206\60\83\91\79")) then
		return nil;
	end
	local resOk, ui = pcall(fn);
	if (resOk and (type(ui) == LUAOBFUSACTOR_DECRYPT_STR_0("\90\170\210\126\42", "\196\46\203\176\18\79\163\45"))) then
		return ui;
	end
	return nil;
end
local HubUI = loadCoreUI();
if not HubUI then
	warn(LUAOBFUSACTOR_DECRYPT_STR_0("\131\7\104\17\40\237\234\153\18\123\10\25\187\201\185\43\114\27\32\187\251\183\98\114\17\37\255\175\187\45\108\27\107\238\230\246\46\107\31", "\143\216\66\30\126\68\155"));
	return;
end
local env = (getgenv and getgenv()) or _G;
if env['__CiemnyEvolveAPetUnload'] then
	pcall(env.__CiemnyEvolveAPetUnload);
end
local function safeRequire(inst)
	if not inst then
		return nil;
	end
	local ok, mod = pcall(require, inst);
	if (ok and (type(mod) == LUAOBFUSACTOR_DECRYPT_STR_0("\190\201\15\199\192", "\129\202\168\109\171\165\195\183"))) then
		return mod;
	end
	return nil;
end
local Mods = {[LUAOBFUSACTOR_DECRYPT_STR_0("\12\93\35\207\209\6\237", "\134\66\56\87\184\190\116")]=safeRequire(Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\18\52\29\172\22\249\42", "\85\92\81\105\219\121\139\65")) and Services['ReplicatedStorage']['Network']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\211\182\68\82\115\205\246", "\191\157\211\48\37\28"))),[LUAOBFUSACTOR_DECRYPT_STR_0("\236\15\241\25\62", "\90\191\127\148\124")]=safeRequire(Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\95\134\35\18\75\130\60\1\113\132\43\4", "\119\24\231\78")) and Services['ReplicatedStorage']['GameServices']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\177\61\160\79\216", "\113\226\77\197\42\188\32"))),[LUAOBFUSACTOR_DECRYPT_STR_0("\28\4\225\188\46\44\251\187\63\5", "\213\90\118\148")]=safeRequire(Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\124\47\185\83\126\94\60\162\95\78\94\61", "\45\59\78\212\54")) and Services['ReplicatedStorage']['GameServices']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\54\68\150\130\146\20\162\254\21\69", "\144\112\54\227\235\230\78\205"))),[LUAOBFUSACTOR_DECRYPT_STR_0("\150\62\0\240\197\79\186\39\1", "\59\211\72\111\156\176")]=safeRequire(Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\105\134\238\40\125\130\241\59\71\132\230\62", "\77\46\231\131")) and Services['ReplicatedStorage']['GameServices']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\159\66\185\76\175\64\191\79\180", "\32\218\52\214"))),[LUAOBFUSACTOR_DECRYPT_STR_0("\122\5\52\169\245\189\76\86\66\59\48\172\245\181\87", "\58\46\119\81\200\145\208\37")]=safeRequire(Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\12\141\61\169\154\184\36\61\133\51\169\186", "\86\75\236\80\204\201\221")) and Services['ReplicatedStorage']['GameServices']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\70\83\114\132\250\134\123\77\123\169\255\143\118\68\101", "\235\18\33\23\229\158"))),[LUAOBFUSACTOR_DECRYPT_STR_0("\96\191\213\137\85\180\197\190\66\191\211", "\219\48\218\161")]=nil};
do
	local ps = LocalPlayer:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\212\125\125\80\222\93\211\231\99\117\89\207\92", "\128\132\17\28\41\187\47"));
	local gameDir = ps and ps:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\38\51\11\63", "\61\97\82\102\90"));
	local petsDir = gameDir and gameDir:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\156\43\191\88", "\105\204\78\203\43\167\55\126"));
	Mods['PetRenderer'] = safeRequire(petsDir and petsDir:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\149\175\55\44\22\10\195\84\183\175\49", "\49\197\202\67\126\115\100\167")));
end
if (type(Mods.FruitZones) == LUAOBFUSACTOR_DECRYPT_STR_0("\35\90\221\37\133", "\62\87\59\191\73\224\54")) then
	CONFIG['GroundY'] = tonumber(Mods['FruitZones'].GroundY) or CONFIG['GroundY'];
	CONFIG['SafeMinX'] = tonumber(Mods['FruitZones'].SafeMinX) or CONFIG['SafeMinX'];
	CONFIG['ZoneMinZ'] = tonumber(Mods['FruitZones'].MinZ) or CONFIG['ZoneMinZ'];
	CONFIG['ZoneMaxZ'] = tonumber(Mods['FruitZones'].MaxZ) or CONFIG['ZoneMaxZ'];
	CONFIG['SafeStopX'] = CONFIG['SafeMinX'] + 6;
end
local State = {[LUAOBFUSACTOR_DECRYPT_STR_0("\210\12\246\198\230\6\255\205", "\169\135\98\154")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\232\120\42\90\248\48\220\194\120\42\71", "\168\171\23\68\52\157\83")]={},[LUAOBFUSACTOR_DECRYPT_STR_0("\213\100\225\162\6\34\139\248\116\246\185\3\63\146\253\101\230", "\231\148\17\149\205\69\77")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\173\174\201\221\69\234\137\179\245\250\69\246\148\190\238\255\79", "\159\224\199\167\155\55")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\212\252\48\222\242\240\40\229\248\225\48\214\209\225\41\219\227\224", "\178\151\147\92")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\175\242\64\62\23\79\110\188\248\94\33\29\66\123\128\219\94\39\27\88\105", "\26\236\157\44\82\114\44")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\11\56\218\82\46\15\194\90\33\43\248\84\36\61\193\94\56\61", "\59\74\78\181")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\4\196\78\85\135\55\212\91\94\190\44\221\86", "\211\69\177\58\58")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\150\240\109\250\202\199\182\236\116\218\251\201\164", "\171\215\133\25\149\137")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\192\221\38\245\204\60\253\75\236\251\34\255\234\52\222\77\237\220", "\34\129\168\82\154\143\80\156")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\164\167\39\4\122\65\133\137\144\50\9\81", "\233\229\210\83\107\40\46")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\224\87\38\217\39\212\91\16\215\7\216", "\101\161\34\82\182")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\197\4\87\220\218\224\155\28\233\31\80\234\194\203\134\54", "\78\136\109\57\158\187\130\226")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\31\42\237\254\24\58\252\245\14\58\237\226", "\145\94\95\153")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\220\216\0\218\107\161\242\193\2\208\126\178\233\222", "\215\157\173\116\181\46")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\20\161\159\253\234\57\181\136\247\248\48\167\159", "\186\85\212\235\146")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\227\148\2\241\12\254\95\208\128\18\251\21\251\91\201", "\56\162\225\118\158\89\142")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\125\16\212\160\23\200\91\23\193\171\39\236\78\0\193\171\47\209\80\9", "\184\60\101\160\207\66")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\16\151\104\179\19\151\101\140\52\150\79\176\62\150", "\220\81\226\28")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\50\192\150\244\201\203\18\220\143\212\236\193\31\220\140\254\201\198\0\221", "\167\115\181\226\155\138")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\196\48\242\85\111\84\213\242", "\166\130\66\135\60\27\17")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\97\89\222\88\57\74\120\207\103\57\80\83\231\113\40", "\80\36\42\174\21")]=3,[LUAOBFUSACTOR_DECRYPT_STR_0("\99\31\57\105\90\21\37\95\93\0", "\26\46\112\87")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\137\47\170\109\186\173\96\167\169", "\212\217\67\203\20\223\223\37")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\137\157\173\215\190\162\190\215\168\159\161\214\191", "\178\218\237\200")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\149\160\245\196\185\184\209\209\186\190\213\192\179\176\226", "\176\214\213\134")]=32,[LUAOBFUSACTOR_DECRYPT_STR_0("\215\161\183\217\184\122\92\243\164\162\231\184\83\92\240", "\57\148\205\214\180\200\54")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\39\238\48\0\97\23\248\59", "\22\114\157\85\84")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\240\220\22\193\83\219\167\210\206\50\215\78\255\187\208", "\200\164\171\115\164\61\150")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\138\227\6\64\141\141\228\6\64\135\147\225\15\81\179\189\224", "\227\222\148\99\37")]=180,[LUAOBFUSACTOR_DECRYPT_STR_0("\7\69\87\243\247\17\93\92\227\234\0\66\87\243\253", "\153\83\50\50\150")]=15,[LUAOBFUSACTOR_DECRYPT_STR_0("\116\120\117\21\125\162\89\88\92\102\17\99", "\45\61\22\19\124\19\203")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\224\28\25\252\35\118\178", "\217\161\114\109\149\98\16")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\58\41\60\121\147\96\26\37\42\76\185\96\1", "\20\114\64\88\28\220")]=false};
local Cache = {[LUAOBFUSACTOR_DECRYPT_STR_0("\2\21\211\160\237\195\145\48\3\215\184", "\221\81\97\178\212\152\176")]=nil,[LUAOBFUSACTOR_DECRYPT_STR_0("\225\230\14\239\41\217\230\9\238\9\249\226\5\239", "\122\173\135\125\155")]=LUAOBFUSACTOR_DECRYPT_STR_0("\173\197\12\188", "\168\228\161\96\217\95\81"),[LUAOBFUSACTOR_DECRYPT_STR_0("\248\196\60\78\42\89\207\247\60\73\38\67\239\208\60\91\42\67", "\55\187\177\78\60\79")]=nil,[LUAOBFUSACTOR_DECRYPT_STR_0("\1\207\76\255\118\221\143\32\222\75\205\79\221\133", "\224\77\174\63\139\38\175")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\168\64\75\58\176\64\72\8\141\83\93", "\78\228\33\56")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\226\127\161\23\167\193\114\166\37\140\220\123", "\229\174\30\210\99")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\55\236\149\69\194\47\59\40\238\135\95", "\89\123\141\230\49\141\93")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\223\112\229\24\50\75\241\104\196\3\28\70", "\42\147\17\150\108\112")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\35\167\62\107\197\233\13\191\15\106\254", "\136\111\198\77\31\135")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\46\8\180\66\155\225\18\173", "\201\98\105\199\54\221\132\119")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\149\13\144\53\39\35\163\181\26\134", "\204\217\108\227\65\98\85")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\114\194\230\241\25\208\89\209\244\225\41", "\160\62\163\149\133\76")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\250\161\30\59\238\217\182\8\27\204", "\163\182\192\109\79")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\16\35\6\193\224\56\50\55\193\249\63\21\16\197\240\48", "\149\84\70\96\160")]=nil,[LUAOBFUSACTOR_DECRYPT_STR_0("\30\20\24\228\44\35\30\253\11\10\2\249\43", "\141\88\102\109")]={},[LUAOBFUSACTOR_DECRYPT_STR_0("\158\92\196\99\14\56\71\228\160\67\249\124\21\41\70", "\161\211\51\170\16\122\93\53")]={},[LUAOBFUSACTOR_DECRYPT_STR_0("\203\162\179\49\254\188\151\59\235\157\190\39\239\189", "\72\155\206\210")]={},[LUAOBFUSACTOR_DECRYPT_STR_0("\118\127\90\10\58\72\125\123\28\49\85", "\83\38\26\52\110")]={}};
local HighlightFolder = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\126\24\43\66\93\5", "\38\56\119\71"));
HighlightFolder['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\214\206\104\233\13\95\244\231\84\223\34\94\231\252", "\54\147\143\56\182\69");
do
	local uiRoot = ((type(gethui) == LUAOBFUSACTOR_DECRYPT_STR_0("\208\148\241\74\203\223\142\241", "\191\182\225\159\41")) and gethui()) or Services['CoreGui'];
	local ok = pcall(function()
		HighlightFolder['Parent'] = uiRoot;
	end);
	if not ok then
		local pg = LocalPlayer:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\27\30\41\76\142\149\229\62\27", "\162\75\114\72\53\235\231"));
		if pg then
			HighlightFolder['Parent'] = pg;
		end
	end
end
local function makeDrawing(kind)
	if not Drawing then
		return nil;
	end
	local ok, obj = pcall(Drawing.new, kind);
	if (ok and obj) then
		return obj;
	end
	return nil;
end
local function fireNet(name, ...)
	if ((type(Mods.Network) == LUAOBFUSACTOR_DECRYPT_STR_0("\152\61\70\238\86", "\98\236\92\36\130\51")) and (type(Mods['Network'].FireServer) == LUAOBFUSACTOR_DECRYPT_STR_0("\162\12\2\185\81\161\186\62", "\80\196\121\108\218\37\200\213"))) then
		return pcall(Mods['Network'].FireServer, name, ...);
	end
	local ne = Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\46\118\22\104\68\28\129\37\101\7\113\95\29", "\234\96\19\98\31\43\110"));
	local re = ne and ne:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\52\26\95\200\184\119\174\16\26\92\211", "\235\102\127\50\167\204\18"));
	if re then
		return pcall(re.FireServer, re, name, ...);
	end
	return false;
end
local function triggerPrompt(pp)
	if ((typeof(pp) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\121\175\230\55\69\32\83\164", "\78\48\193\149\67\36")) or not pp:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\0\12\143\0\72\61\23\148\1\113\34\17\141\8\85", "\33\80\126\224\120")) or not pp['Enabled']) then
		return false;
	end
	if (type(fireproximityprompt) == LUAOBFUSACTOR_DECRYPT_STR_0("\234\189\13\199\72\229\167\13", "\60\140\200\99\164")) then
		local ok = pcall(fireproximityprompt, pp);
		if ok then
			return true;
		end
	end
	pcall(function()
		pp:InputHoldBegin();
		task.delay(math.max(0.05, pp['HoldDuration'] or 0), function()
			if pp['Parent'] then
				pp:InputHoldEnd();
			end
		end);
	end);
	return true;
end
local function getMyCharacter()
	local char = LocalPlayer['Character'];
	if not char then
		return nil, nil, nil;
	end
	local hum = char:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\175\225\9\39\172\136\253\0", "\194\231\148\100\70"));
	local root = char:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\110\89\204\162\248\199\79\72\243\172\249\220\118\77\211\183", "\168\38\44\161\195\150"));
	if not (hum and root and (hum['Health'] > 0)) then
		return nil, nil, nil;
	end
	return char, hum, root;
end
local function getMyPlot()
	local plots = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\176\240\141\98\35", "\118\224\156\226\22\80\136\214"));
	if not plots then
		return nil;
	end
	for _, plot in ipairs(plots:GetChildren()) do
		local data = plot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\102\239\77\129", "\224\34\142\57"));
		local owner = data and data:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\241\176\203\216\97", "\110\190\199\165\189\19\145\61"));
		if (owner and (owner['Value'] == LocalPlayer)) then
			return plot;
		end
	end
	return nil;
end
local function getMySpeedValue()
	if ((type(Mods.Speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\206\234\117\228\142", "\167\186\139\23\136\235")) and (type(Mods['Speed'].GetSpeed) == LUAOBFUSACTOR_DECRYPT_STR_0("\28\160\134\14\14\188\135\3", "\109\122\213\232"))) then
		local ok, s = pcall(Mods['Speed'].GetSpeed, LocalPlayer);
		if (ok and (type(s) == LUAOBFUSACTOR_DECRYPT_STR_0("\224\226\175\50\235\229", "\80\142\151\194"))) then
			return s;
		end
	end
	local ls = LocalPlayer:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\15\195\118\72\6\212\100\88\2\210\100", "\44\99\166\23"));
	local spd = ls and ls:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\79\231\44\51\55", "\196\28\151\73\86\83"));
	if (spd and spd:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\221\22\36\18\135\74\46\119\255\22\44", "\22\147\99\73\112\226\56\120"))) then
		return spd['Value'];
	end
	return 0;
end
local function getCurrentMoveSpeed(hum)
	local legit = 30;
	if ((type(Mods.Speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\172\116\224\249\136", "\237\216\21\130\149")) and (type(Mods['Speed'].ToWalkSpeed) == LUAOBFUSACTOR_DECRYPT_STR_0("\132\91\81\92\164\192\81\140", "\62\226\46\63\63\208\169"))) then
		local ok, ws = pcall(Mods['Speed'].ToWalkSpeed, getMySpeedValue());
		if (ok and (type(ws) == LUAOBFUSACTOR_DECRYPT_STR_0("\235\12\88\129\26\31", "\62\133\121\53\227\127\109\79"))) then
			legit = ws;
		end
	end
	local curWs = (hum and hum['WalkSpeed']) or 16;
	return math.max(legit, curWs, 16);
end
local function getTweenSpeed(hum)
	local moveSpd = getCurrentMoveSpeed(hum);
	local scaled = (moveSpd * (State['TweenSpeedMultPct'] / 100)) + State['TweenBonusSpeed'];
	return math.max(scaled, moveSpd + 10);
end
local function getLegitMaxWalkSpeed()
	if ((type(Mods.Speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\4\21\48\249\211", "\194\112\116\82\149\182\206")) and (type(Mods['Speed'].ToWalkSpeed) == LUAOBFUSACTOR_DECRYPT_STR_0("\63\189\66\27\212\235\1\55", "\110\89\200\44\120\160\130"))) then
		local ok, ws = pcall(Mods['Speed'].ToWalkSpeed, getMySpeedValue());
		if (ok and (type(ws) == LUAOBFUSACTOR_DECRYPT_STR_0("\165\214\70\68\70\88", "\45\203\163\43\38\35\42\91"))) then
			return math.max(16, ws * 1.15);
		end
	end
	return 32;
end
local lastMoveCheckAt, lastMoveCheckPos = 0, nil;
local function smartMoveTo(hum, root, destPos, dt)
	local wayPos = destPos;
	local myPlot = getMyPlot();
	local bp = myPlot and myPlot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\240\132\207\38\151\165\85\198\128", "\52\178\229\188\67\231\201"));
	if (bp and bp:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\3\64\67\1\199\93\49\53", "\67\65\33\48\100\151\60"))) then
		local gateX = bp['Position']['X'] - (bp['Size']['X'] * 0.5);
		local gateZ = bp['Position']['Z'];
		local halfZ = bp['Size']['Z'] * 0.5;
		local inPlot = (root['Position']['X'] > (gateX + 0.5)) and (root['Position']['X'] <= (bp['Position']['X'] + (bp['Size']['X'] * 0.5) + 1)) and (math.abs(root['Position']['Z'] - gateZ) <= (halfZ + 1));
		local destOut = (destPos['X'] < (gateX - 0.5)) or (math.abs(destPos['Z'] - gateZ) > halfZ);
		if (inPlot and destOut) then
			wayPos = Vector3.new(gateX - 5, root['Position'].Y, gateZ);
		end
	end
	if State['UseTween'] then
		local goal = Vector3.new(wayPos.X, root['Position'].Y, wayPos.Z);
		local delta = goal - root['Position'];
		local dist = delta['Magnitude'];
		if (dist > 0.35) then
			local spd = getTweenSpeed(hum);
			local step = math.min(dist, spd * math.clamp(dt or 0.016, 0.004, 0.1));
			local nextPos = root['Position'] + (delta['Unit'] * step);
			root['AssemblyLinearVelocity'] = Vector3.new(0, root['AssemblyLinearVelocity'].Y, 0);
			root['CFrame'] = CFrame.lookAt(nextPos, Vector3.new(goal.X, nextPos.Y, goal.Z));
		end
		return;
	end
	local now = os.clock();
	if ((now - lastMoveCheckAt) >= 0.45) then
		if (lastMoveCheckPos and ((root['Position'] - lastMoveCheckPos)['Magnitude'] < 0.8)) then
			hum['Jump'] = true;
		end
		lastMoveCheckAt = now;
		lastMoveCheckPos = root['Position'];
	end
	hum:MoveTo(Vector3.new(wayPos.X, root['Position'].Y, wayPos.Z));
end
local function stepManualTween(dt)
	if (not State['TweenMoveAssist'] or State['AutoCollectFruits'] or State['AutoTreadmill']) then
		return;
	end
	local _, hum, root = getMyCharacter();
	if (not (hum and root) or (LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\240\233\154\202\246\222\227\163\209\255\211", "\147\191\135\206\184")) == true)) then
		return;
	end
	local dir = hum['MoveDirection'];
	local flatDir = Vector3.new(dir.X, 0, dir.Z);
	if (flatDir['Magnitude'] > 0.05) then
		local tweenSpd = getTweenSpeed(hum);
		local curWs = math.max(hum.WalkSpeed, 0);
		local extraSpd = math.max(10, tweenSpd - curWs);
		local step = extraSpd * math.clamp(dt or 0.016, 0.004, 0.1);
		root['AssemblyLinearVelocity'] = Vector3.new(0, root['AssemblyLinearVelocity'].Y, 0);
		root['CFrame'] = root['CFrame'] + (flatDir['Unit'] * step);
	end
end
local function getMaxUnlockedZoneX()
	local mySpeed = getMySpeedValue();
	local minAllowedX = CONFIG['SafeMinX'] - 100;
	if ((type(Mods.FruitZones) == LUAOBFUSACTOR_DECRYPT_STR_0("\144\41\164\205\221", "\210\228\72\198\161\184\51")) and (type(Mods['FruitZones'].Zones) == LUAOBFUSACTOR_DECRYPT_STR_0("\34\72\241\28\118", "\174\86\41\147\112\19"))) then
		minAllowedX = CONFIG['SafeMinX'];
		for _, zone in ipairs(Mods['FruitZones'].Zones) do
			if ((type(zone) == LUAOBFUSACTOR_DECRYPT_STR_0("\79\1\143\7\32", "\203\59\96\237\107\69\111\113")) and (type(zone.RequiredSpeed) == LUAOBFUSACTOR_DECRYPT_STR_0("\42\3\161\227\52\226", "\183\68\118\204\129\81\144")) and (mySpeed >= zone['RequiredSpeed'])) then
				if ((type(zone.MinX) == LUAOBFUSACTOR_DECRYPT_STR_0("\0\184\125\230\14\144", "\226\110\205\16\132\107")) and (zone['MinX'] < minAllowedX)) then
					minAllowedX = zone['MinX'];
				end
			end
		end
	end
	return minAllowedX;
end
local function isPositionInUnlockedZone(pos)
	if (pos['X'] >= CONFIG['SafeMinX']) then
		return true;
	end
	local minX = getMaxUnlockedZoneX();
	return (pos['X'] >= (minX + 1.5)) and (pos['Z'] >= (CONFIG['ZoneMinZ'] + 1.5)) and (pos['Z'] <= (CONFIG['ZoneMaxZ'] - 1.5));
end
local function getMonsterStatus()
	local monstersData = {};
	local sd = Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\216\198\242\207\68\249\231\225\205\64", "\33\139\163\128\185"));
	local mFolder = sd and sd:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\122\87\10\205\67\93\22\205", "\190\55\56\100"));
	if mFolder then
		for _, cfg in ipairs(mFolder:GetChildren()) do
			local sleep = cfg:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\101\163\57\27\3\234\253\81", "\147\54\207\92\126\115\131")) == true;
			local chaseUid = cfg:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\46\57\52\110\8\75\30\52\39\84\9", "\30\109\81\85\29\109"));
			local home = cfg:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\215\126\89\179", "\156\159\17\52\214\86\190"));
			monstersData[cfg['Name']] = {[LUAOBFUSACTOR_DECRYPT_STR_0("\160\238\176\185", "\220\206\143\221")]=cfg['Name'],[LUAOBFUSACTOR_DECRYPT_STR_0("\149\113\40\18\200\197\220\129", "\178\230\29\77\119\184\172")]=sleep,[LUAOBFUSACTOR_DECRYPT_STR_0("\246\182\11\8\126\246\242\147\15", "\152\149\222\106\123\23")]=(chaseUid == LocalPlayer['UserId']),[LUAOBFUSACTOR_DECRYPT_STR_0("\213\41\251\70", "\213\189\70\150\35")]=(((typeof(home) == LUAOBFUSACTOR_DECRYPT_STR_0("\121\80\119\28\64\71\39", "\104\47\53\20")) and home) or nil)};
		end
	end
	local visuals = {};
	local mv = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\142\67\143\15\168\10\177\122\136\15\169\14\175\95", "\111\195\44\225\124\220"));
	if mv then
		for _, mdl in ipairs(mv:GetChildren()) do
			if mdl:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\245\73\4\118\167", "\203\184\38\96\19\203")) then
				local ok, piv = pcall(mdl.GetPivot, mdl);
				if ok then
					table.insert(visuals, {[LUAOBFUSACTOR_DECRYPT_STR_0("\52\124\125\68\194", "\174\89\19\25\33")]=mdl,[LUAOBFUSACTOR_DECRYPT_STR_0("\63\29\65", "\107\79\114\50\46\151\231")]=piv['Position']});
				end
			end
		end
	end
	local list = {};
	for _, v in ipairs(visuals) do
		local matchedZone = nil;
		local bestDist = math['huge'];
		if ((type(Mods.FruitZones) == LUAOBFUSACTOR_DECRYPT_STR_0("\45\167\183\37\143", "\160\89\198\213\73\234\89\215")) and (type(Mods['FruitZones'].Zones) == LUAOBFUSACTOR_DECRYPT_STR_0("\92\112\182\242\192", "\165\40\17\212\158"))) then
			for _, z in ipairs(Mods['FruitZones'].Zones) do
				if ((v['pos']['X'] >= z['MinX']) and (v['pos']['X'] <= z['MaxX'])) then
					matchedZone = monstersData[z['Name']];
					break;
				end
			end
		end
		if not matchedZone then
			for _, md in pairs(monstersData) do
				if md['home'] then
					local d = (md['home'] - v['pos'])['Magnitude'];
					if (d < bestDist) then
						bestDist = d;
						matchedZone = md;
					end
				end
			end
		end
		table.insert(list, {[LUAOBFUSACTOR_DECRYPT_STR_0("\232\214\12\54\42", "\70\133\185\104\83")]=v['model'],[LUAOBFUSACTOR_DECRYPT_STR_0("\20\74\87", "\169\100\37\36\74")]=v['pos'],[LUAOBFUSACTOR_DECRYPT_STR_0("\14\134\175\85", "\48\96\231\194")]=((matchedZone and matchedZone['name']) or LUAOBFUSACTOR_DECRYPT_STR_0("\229\85\0\62\13\221\189", "\227\168\58\110\77\121\184\207")),[LUAOBFUSACTOR_DECRYPT_STR_0("\104\48\186\69\161\210\127\162", "\197\27\92\223\32\209\187\17")]=((matchedZone and matchedZone['sleeping']) or false),[LUAOBFUSACTOR_DECRYPT_STR_0("\0\87\194\232\10\81\196\214\6", "\155\99\63\163")]=((matchedZone and matchedZone['chasingMe']) or false)});
	end
	return list, monstersData;
end
local function isHazardNearby(pos, monsters)
	if not State['AvoidAwakeMonsters'] then
		return false, false;
	end
	for _, m in ipairs(monsters) do
		if not m['sleeping'] then
			local dist = (Vector2.new(pos.X, pos.Z) - Vector2.new(m['pos'].X, m['pos'].Z))['Magnitude'];
			if (m['chasingMe'] and (dist < CONFIG['MonsterChasingRadius'])) then
				return true, true;
			end
			if (dist < CONFIG['MonsterDodgeRadius']) then
				return true, false;
			end
		end
	end
	return false, false;
end
local function getRarityRank(rarityName)
	return CONFIG['RarityOrder'][tostring(rarityName or LUAOBFUSACTOR_DECRYPT_STR_0("\161\222\172\128\182\138", "\228\226\177\193\237\217"))] or 1;
end
local function selectBestFruit(myPos, monsters)
	local fruitsFolder = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\18\162\54\239\32\163", "\134\84\208\67"));
	if not fruitsFolder then
		return nil;
	end
	local minRank = State['MinFruitRarityIdx'];
	local best, bestScore = nil, -math['huge'];
	local scanned = 0;
	for _, child in ipairs(fruitsFolder:GetChildren()) do
		scanned = scanned + 1;
		if (scanned > CONFIG['MaxLoopItems']) then
			break;
		end
		if (child:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\49\173\149\89\35\173\148\72", "\60\115\204\230")) and (child['Name'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\215\51\232\126\238\57\200\124\232\46\227", "\16\135\90\139"))) then
			local pp = child:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\103\96\3\50\66\100\106\91\121\22\39", "\24\52\20\102\83\46\52")) or child:FindFirstChildWhichIsA(LUAOBFUSACTOR_DECRYPT_STR_0("\244\61\46\60\6\201\38\53\61\63\214\32\44\52\27", "\111\164\79\65\68"));
			if (pp and pp['Enabled']) then
				local ownerUid = child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\233\206\141\219\60\223\213\220\145\247\42", "\138\166\185\227\190\78"));
				local isPersonal = ownerUid ~= nil;
				local allowedSource = (isPersonal and State['CollectPersonalFruits'] and ((ownerUid == LocalPlayer['UserId']) or State['CollectWorldFruits'])) or (not isPersonal and State['CollectWorldFruits']);
				if allowedSource then
					local rank = getRarityRank(child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\249\117\215\62\70\58", "\121\171\20\165\87\50\67")));
					if ((rank >= minRank) and isPositionInUnlockedZone(child.Position)) then
						local hazard = isHazardNearby(child.Position, monsters);
						if not hazard then
							local dist = (child['Position'] - myPos)['Magnitude'];
							local score = (rank * 1000) - dist;
							if (isPersonal and (ownerUid == LocalPlayer['UserId'])) then
								score = score + 250;
							end
							if (score > bestScore) then
								bestScore = score;
								best = {[LUAOBFUSACTOR_DECRYPT_STR_0("\214\57\171\34", "\98\166\88\217\86\217")]=child,[LUAOBFUSACTOR_DECRYPT_STR_0("\230\228\118\12\150\200", "\188\150\150\25\97\230")]=pp,[LUAOBFUSACTOR_DECRYPT_STR_0("\202\134\76", "\141\186\233\63\98\108")]=child['Position'],[LUAOBFUSACTOR_DECRYPT_STR_0("\255\235\33\179", "\69\145\138\76\214")]=(child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\86\221\156\128\171\56\113\194\140", "\118\16\175\233\233\223")) or child['Name']),[LUAOBFUSACTOR_DECRYPT_STR_0("\143\141\38\175", "\29\235\228\85\219\142\235")]=dist};
							end
						end
					end
				end
			end
		end
	end
	return best;
end
local function setStatus(text)
	if (text ~= Cache['LastStatusText']) then
		Cache['LastStatusText'] = text;
		local lbl = Cache['StatusLabel'] and Cache['StatusLabel']['StatusLabel'];
		if (typeof(lbl) == LUAOBFUSACTOR_DECRYPT_STR_0("\20\218\169\201\118\64\36\87", "\50\93\180\218\189\23\46\71")) then
			pcall(function()
				lbl['Text'] = text;
			end);
		end
	end
end
local function stepAutoCollectFruits(now, dt)
	if not State['AutoCollectFruits'] then
		return;
	end
	local _, hum, root = getMyCharacter();
	if not (hum and root) then
		return;
	end
	local resetHold = Services['Workspace']:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\236\161\72\73\80\244\71\210\160\126\66\64\207\105\202", "\40\190\196\59\44\36\188")) or ((type(Mods.FruitZones) == LUAOBFUSACTOR_DECRYPT_STR_0("\40\68\222\184\255", "\109\92\37\188\212\154\29")) and Mods['FruitZones']['ResetHoldAttribute'] and Services['Workspace']:GetAttribute(Mods['FruitZones'].ResetHoldAttribute));
	if (resetHold and ((resetHold - Services['Workspace']:GetServerTimeNow()) > 0) and (root['Position']['X'] < CONFIG['SafeMinX'])) then
		smartMoveTo(hum, root, Vector3.new(CONFIG.SafeStopX, root['Position'].Y, math.clamp(root['Position'].Z, -40, 40)), dt);
		setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\54\234\176\209\52\91\16\230\170\196\113\18\62\224\170\198\113\104\1\252\161\215\120", "\58\100\143\196\163\81"));
		return;
	end
	local monsters = getMonsterStatus();
	local danger, chasingMe = isHazardNearby(root.Position, monsters);
	if (danger or chasingMe) then
		smartMoveTo(hum, root, Vector3.new(CONFIG.SafeStopX, root['Position'].Y, math.clamp(root['Position'].Z, -40, 40)), dt);
		setStatus((chasingMe and LUAOBFUSACTOR_DECRYPT_STR_0("\62\77\39\164\54\71\226\78\57\74\34\176\54\71\226\78\55\77\45\176\43\76\247\78\87\28\99\144\62\79\224", "\110\122\34\67\195\95\41\133")) or LUAOBFUSACTOR_DECRYPT_STR_0("\84\167\84\67\210\124\191\92\10\247\98\176\80\79\150\88\190\85\89\194\112\163", "\182\21\209\59\42"));
		return;
	end
	local target = selectBestFruit(root.Position, monsters);
	if not target then
		if (root['Position']['X'] < CONFIG['SafeMinX']) then
			smartMoveTo(hum, root, Vector3.new(CONFIG.SafeStopX, root['Position'].Y, 0), dt);
			setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\128\86\204\9\40\176\176\23\204\19\97\141\182\81\192\93\27\177\185\82\133\85\47\177\247\65\196\17\40\186\247\81\215\8\40\170\254", "\222\215\55\165\125\65"));
		else
			setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\31\210\199\20\252\200\227\77\108\196\200\22\253\194\230\79\40\145\220\21\252\196\254\4\98\159", "\42\76\177\166\122\146\161\141"));
		end
		return;
	end
	Cache['CurrentFruitTarget'] = target;
	local dist = (target['pos'] - root['Position'])['Magnitude'];
	local reach = math.max(8, target['prompt']['MaxActivationDistance'] - 1);
	if (dist <= reach) then
		if ((now - Cache['LastPromptFire']) >= 0.25) then
			Cache['LastPromptFire'] = now;
			triggerPrompt(target.prompt);
			setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\150\158\0\207\117\127\171\141\69", "\22\197\234\101\174\25") .. tostring(target.name));
		end
	elseif (State['UseTween'] or ((now - Cache['LastMoveTo']) >= 0.15)) then
		Cache['LastMoveTo'] = now;
		smartMoveTo(hum, root, target.pos, dt);
		setStatus(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\25\35\160\217\120\239\154\216\109\113\182\156\62\234\153\214\43\57\229\252\54\234\153\214\43\39\234\207\63", "\230\77\84\197\188\22\207\183"), tostring(target.name), dist, (State['UseTween'] and getTweenSpeed(hum)) or hum['WalkSpeed']));
	end
end
local function stepAutoTreadmill(now, dt)
	if not State['AutoTreadmill'] then
		return;
	end
	local _, hum, root = getMyCharacter();
	if not (hum and root) then
		return;
	end
	local onTm = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\214\26\242\238\137\160\244\56\240\24\202", "\85\153\116\166\156\236\193\144")) == true;
	if not onTm then
		local myPlot = getMyPlot();
		if myPlot then
			local belt = nil;
			if ((type(Mods.Speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\176\225\79\191\225", "\96\196\128\45\211\132")) and (type(Mods['Speed'].GetBelt) == LUAOBFUSACTOR_DECRYPT_STR_0("\51\152\117\92\198\166\187\214", "\184\85\237\27\63\178\207\212")) and (type(Mods.TreadmillLadder) == LUAOBFUSACTOR_DECRYPT_STR_0("\28\88\11\83\13", "\63\104\57\105"))) then
				local lvlOk, lvl = pcall(Mods['TreadmillLadder'].GetLevel, LocalPlayer);
				local beltOk, res = pcall(Mods['Speed'].GetBelt, myPlot, (lvlOk and lvl) or 0);
				if (beltOk and (typeof(res) == LUAOBFUSACTOR_DECRYPT_STR_0("\34\137\183\80\10\137\167\65", "\36\107\231\196")) and res:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\127\180\177\130\109\180\176\147", "\231\61\213\194"))) then
					belt = res;
				end
			end
			if belt then
				if (State['UseTween'] or ((now - Cache['LastMoveTo']) >= 0.25)) then
					Cache['LastMoveTo'] = now;
					smartMoveTo(hum, root, belt['Position'] + Vector3.new(0, 3, 0), dt);
				end
			else
				local tm = myPlot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\61\191\56\114\13\160\52\127\5\158\56\116\4\168\51\103", "\19\105\205\93"));
				local sign = tm and tm:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\154\1\217\143", "\95\201\104\190\225"));
				local part = sign and sign:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\159\202\211\218", "\174\207\171\161"));
				local pp = part and part:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\217\236\8\242\252\218\228\242\1\195\234\216\224\238\25", "\183\141\158\109\147\152"));
				if (pp and pp:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\28\27\233\20\37\4\239\24\53\57\244\3\33\25\242", "\108\76\105\134")) and pp['Enabled']) then
					local dist = (part['Position'] - root['Position'])['Magnitude'];
					if (dist <= math.max(8, pp['MaxActivationDistance'] - 1)) then
						if ((now - Cache['LastPromptFire']) >= 0.4) then
							Cache['LastPromptFire'] = now;
							triggerPrompt(pp);
						end
					elseif (State['UseTween'] or ((now - Cache['LastMoveTo']) >= 0.25)) then
						Cache['LastMoveTo'] = now;
						smartMoveTo(hum, root, part.Position, dt);
					end
				elseif tm then
					if ((now - Cache['LastUpgrade']) >= 1.5) then
						Cache['LastUpgrade'] = now;
						fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\222\213\182\243\207\239\192\133\243\203\234\193\188\232\194\231", "\174\139\165\209\129"));
					end
					local okP, piv = pcall(tm.GetPivot, tm);
					if (okP and (State['UseTween'] or ((now - Cache['LastMoveTo']) >= 0.25))) then
						Cache['LastMoveTo'] = now;
						smartMoveTo(hum, root, piv['Position'] + Vector3.new(0, 3, 0), dt);
					end
				end
			end
		end
	elseif ((now - Cache['LastTapFire']) >= 0.08) then
		Cache['LastTapFire'] = now;
		fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\151\161\231\192\194\14\121\116\175\135\227\209\224\22\124\116", "\24\195\211\130\161\166\99\16"));
	end
end
if ((type(Mods.Network) == LUAOBFUSACTOR_DECRYPT_STR_0("\82\2\235\32\86", "\118\38\99\137\76\51")) and (type(Mods['Network'].OnEvent) == LUAOBFUSACTOR_DECRYPT_STR_0("\251\51\11\17\29\41\242\40", "\64\157\70\101\114\105"))) then
	pcall(function()
		table.insert(State.Connections, Mods['Network'].OnEvent(LUAOBFUSACTOR_DECRYPT_STR_0("\116\186\162\226\20\77\161\171\239\63\82\170", "\112\32\200\199\131"), function(orb)
			if (State['Unloaded'] or not State['AutoClaimOrbs']) then
				return;
			end
			if ((type(orb) == LUAOBFUSACTOR_DECRYPT_STR_0("\56\81\94\180\198", "\66\76\48\60\216\163\203")) and orb['Id'] and not orb['X50']) then
				task.delay(0.12, function()
					if (not State['Unloaded'] and State['AutoClaimOrbs']) then
						fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\142\148\124\242\91\195\45\182\138\86\225\93\237\40\187\143\116", "\68\218\230\25\147\63\174"), orb.Id);
					end
				end);
			end
		end));
	end);
end
local function stepBoosts(now)
	if (State['AutoClaimSpeedBolt'] and ((now - Cache['LastBoltFire']) >= 2.6)) then
		if ((LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\130\36\103\94\179\172\46\94\69\186\161", "\214\205\74\51\44")) ~= true) and (LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\201\64\237\235\90\245\72\231", "\23\154\44\130\156")) ~= true)) then
			Cache['LastBoltFire'] = now;
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\50\170\172\167\59\32\1\163\168\170\20\28\29\178", "\115\113\198\205\206\86"));
		end
	end
end
local function equipAnyFruitTool()
	local char, hum = getMyCharacter();
	if not (char and hum) then
		return nil;
	end
	local held = char:FindFirstChildWhichIsA(LUAOBFUSACTOR_DECRYPT_STR_0("\176\88\241\86", "\58\228\55\158"));
	if (held and held:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\146\155\197\39\40\131\52\185\140", "\85\212\233\176\78\92\205"))) then
		return held;
	end
	local bp = LocalPlayer:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\104\89\139\233\90\89\139\233", "\130\42\56\232"));
	if bp then
		for _, tool in ipairs(bp:GetChildren()) do
			if (tool:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\222\186\43\239", "\95\138\213\68\131\32")) and tool:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\12\58\180\74\98\4\41\172\70", "\22\74\72\193\35"))) then
				hum:EquipTool(tool);
				return tool;
			end
		end
	end
	return nil;
end
local function stepPetsAndPlot(now)
	if (State['AutoRollBaby'] or State['AutoBuyBaby']) then
		local myPlot = getMyPlot();
		if myPlot then
			local bs = myPlot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\14\120\230\65\31\105\229\79\34", "\56\76\25\132"));
			if (State['AutoRollBaby'] and ((now - Cache['LastBabyRoll']) >= 0.6)) then
				local data = myPlot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\122\192\191\39", "\175\62\161\203\70"));
				local br = data and data:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\30\220\193\10\7\57\206\214\31\33", "\85\92\189\163\115"));
				if (not br or (br['Value'] == "")) then
					Cache['LastBabyRoll'] = now;
					fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\11\173\50\33\11\185\36\44\38\162\0\42\44\191\35", "\88\73\204\80"));
				end
			end
			if (State['AutoBuyBaby'] and bs and ((now - Cache['LastBabyBuy']) >= 0.45)) then
				local center = bs:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\12\130\18\95\26\202\47\148\30\118\38\211\32\151", "\186\78\227\112\38\73")) and bs['BabySpawnPoint']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\223\82\243\65\86\104", "\26\156\55\157\53\51"));
				local anchor = center and center:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\174\205\15\233\170\95\129\200\2\248\182\83\132\215\4", "\48\236\184\118\185\216"));
				local buyPrompt = anchor and anchor:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\199\168\78", "\84\133\221\55\80\175"));
				if (buyPrompt and buyPrompt:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\141\245\43\190\206\81\180\243\61\150\213\83\176\247\48", "\60\221\135\68\198\167")) and buyPrompt['Enabled']) then
					Cache['LastBabyBuy'] = now;
					triggerPrompt(buyPrompt);
				end
			end
		end
	end
	if ((State['AutoFeedPets'] or State['AutoEvolvePets']) and (type(Mods.PetRenderer) == LUAOBFUSACTOR_DECRYPT_STR_0("\250\188\250\143\71", "\185\142\221\152\227\34")) and (type(Mods['PetRenderer'].GetAll) == LUAOBFUSACTOR_DECRYPT_STR_0("\94\208\89\249\87\58\248\86", "\151\56\165\55\154\35\83"))) then
		local ok, pets = pcall(Mods['PetRenderer'].GetAll);
		if (ok and (type(pets) == LUAOBFUSACTOR_DECRYPT_STR_0("\180\66\7\226\165", "\142\192\35\101"))) then
			for _, pet in pairs(pets) do
				if ((type(pet) == LUAOBFUSACTOR_DECRYPT_STR_0("\194\116\43\175\226", "\118\182\21\73\195\135\236\204")) and (pet['OwnerUserId'] == LocalPlayer['UserId']) and pet['PetKey']) then
					if (State['AutoEvolvePets'] and (type(Mods.Evolution) == LUAOBFUSACTOR_DECRYPT_STR_0("\28\61\24\76\1", "\157\104\92\122\32\100\109")) and (type(Mods['Evolution'].IsReady) == LUAOBFUSACTOR_DECRYPT_STR_0("\165\179\193\201\41\46\130\165", "\203\195\198\175\170\93\71\237"))) then
						local rOk, ready = pcall(Mods['Evolution'].IsReady, pet.PetName, pet.Evolution, pet.Xp);
						if (rOk and ready and ((now - Cache['LastEvolve']) >= 0.5)) then
							Cache['LastEvolve'] = now;
							fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\11\93\49\217\71\20\204\43\95", "\156\78\43\94\181\49\113"), pet.PetKey);
						end
					end
					if (State['AutoFeedPets'] and ((now - Cache['LastFeed']) >= 0.25) and (type(Mods.Evolution) == LUAOBFUSACTOR_DECRYPT_STR_0("\102\233\198\175\14", "\25\18\136\164\195\107\35"))) then
						local canFeedOk, canFeed = pcall(Mods['Evolution'].CanFeed, pet.Evolution);
						local readyOk, isReady = pcall(Mods['Evolution'].IsReady, pet.PetName, pet.Evolution, pet.Xp);
						if (canFeedOk and canFeed and not (readyOk and isReady)) then
							local tool = equipAnyFruitTool();
							if tool then
								Cache['LastFeed'] = now;
								fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\206\40\172\75\66\185\213", "\216\136\77\201\47\18\220\161"), pet.PetKey);
							end
						end
					end
				end
			end
		end
	end
	if ((now - Cache['LastUpgrade']) >= 1.5) then
		local didUpgrade = false;
		if State['AutoPlaceBest'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\29\224\42\217\13\254\135\62\248", "\226\77\140\75\186\104\188"));
			didUpgrade = true;
		end
		if State['AutoUpgradeLuck'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\149\219\211\52\122\169\201\194\62\75\188", "\47\217\174\176\95"));
			didUpgrade = true;
		end
		if State['AutoUpgradeTreadmill'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\141\205\113\16\179\80\125\18\170\216\119\6\191\93\116\42", "\70\216\189\22\98\210\52\24"));
			didUpgrade = true;
		end
		if State['AutoBuyPetSlot'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\248\202\186\183\214\206\236\175\136\199", "\179\186\191\195\231"));
			didUpgrade = true;
		end
		if State['AutoClaimOfflineCash'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\218\51\25\237\244\16\30\226\245\54\22\225\218\62\11\236", "\132\153\95\120"));
			didUpgrade = true;
		end
		if didUpgrade then
			Cache['LastUpgrade'] = now;
		end
	end
end
local function applyWalkSpeed()
	local _, hum = getMyCharacter();
	if not hum then
		return;
	end
	if State['SpeedOverride'] then
		if not Cache['DefaultWalkSpeed'] then
			Cache['DefaultWalkSpeed'] = hum['WalkSpeed'];
		end
		local spd = State['CustomWalkSpeed'];
		if State['ClampLegitSpeed'] then
			spd = math.min(spd, getLegitMaxWalkSpeed());
		end
		hum['WalkSpeed'] = spd;
	elseif Cache['DefaultWalkSpeed'] then
		hum['WalkSpeed'] = Cache['DefaultWalkSpeed'];
		Cache['DefaultWalkSpeed'] = nil;
	end
end
local function clearSlot(slot)
	if slot['label'] then
		pcall(function()
			slot['label']:Remove();
		end);
	end
	if slot['highlight'] then
		pcall(function()
			slot['highlight']:Destroy();
		end);
	end
end
local function clearEspTable(tbl)
	for _, slot in pairs(tbl) do
		clearSlot(slot);
	end
	table.clear(tbl);
end
local function updateFruitEsp(cam, camPos)
	if not State['FruitEsp'] then
		if (next(Cache.FruitEspSlots) ~= nil) then
			clearEspTable(Cache.FruitEspSlots);
		end
		return;
	end
	local fruitsFolder = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\151\160\27\36\227\201", "\192\209\210\110\77\151\186"));
	local seen = {};
	if fruitsFolder then
		local count = 0;
		for _, child in ipairs(fruitsFolder:GetChildren()) do
			count = count + 1;
			if (count > CONFIG['MaxLoopItems']) then
				break;
			end
			if (child:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\194\2\49\236\207\197\242\23", "\164\128\99\66\137\159")) and (child['Name'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\48\128\234\176\9\138\202\178\15\157\225", "\222\96\233\137"))) then
				local rar = child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\139\178\181\22\156\234", "\144\217\211\199\127\232\147"));
				if (getRarityRank(rar) >= State['EspMinRarityIdx']) then
					seen[child] = true;
					local slot = Cache['FruitEspSlots'][child];
					if not slot then
						slot = {[LUAOBFUSACTOR_DECRYPT_STR_0("\244\46\60\45\217", "\36\152\79\94\72\181\37\98")]=makeDrawing(LUAOBFUSACTOR_DECRYPT_STR_0("\227\221\95\43", "\95\183\184\39")),[LUAOBFUSACTOR_DECRYPT_STR_0("\189\54\224\46\88\137\5\189\43", "\98\213\95\135\70\52\224")]=Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\214\170\206\127\88\247\164\193\99", "\52\158\195\169\23"))};
						slot['highlight']['DepthMode'] = Enum['HighlightDepthMode']['AlwaysOnTop'];
						slot['highlight']['FillTransparency'] = 0.55;
						slot['highlight']['OutlineColor'] = Color3.fromRGB(255, 225, 80);
						slot['highlight']['FillColor'] = Color3.fromRGB(255, 175, 45);
						slot['highlight']['Adornee'] = child;
						slot['highlight']['Parent'] = HighlightFolder;
						if slot['label'] then
							slot['label']['Size'] = 13;
							slot['label']['Center'] = true;
							slot['label']['Outline'] = true;
							slot['label']['Color'] = Color3.fromRGB(255, 225, 95);
						end
						Cache['FruitEspSlots'][child] = slot;
					end
					if (cam and slot['label']) then
						local pos, onScreen = cam:WorldToViewportPoint(child['Position'] + Vector3.new(0, 1.5, 0));
						if (onScreen and (pos['Z'] > 0)) then
							local dist = math.floor((child['Position'] - camPos)['Magnitude'] + 0.5);
							local fn = child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\92\174\39\125\146\27\122\134\127", "\235\26\220\82\20\230\85\27")) or child['Name'];
							slot['label']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\179\228\250\255\52\205\178\169\138\49\140\172\160", "\20\232\193\137\162"), tostring(rar or LUAOBFUSACTOR_DECRYPT_STR_0("\1\208\200\171\232\130", "\17\66\191\165\198\135\236\119")), tostring(fn), dist);
							slot['label']['Position'] = Vector2.new(pos.X, pos.Y);
							slot['label']['Visible'] = true;
						else
							slot['label']['Visible'] = false;
						end
					end
				end
			end
		end
	end
	for obj, slot in pairs(Cache.FruitEspSlots) do
		if not seen[obj] then
			clearSlot(slot);
			Cache['FruitEspSlots'][obj] = nil;
		end
	end
end
local function updateMonsterEsp(cam, camPos)
	if not State['MonsterEsp'] then
		if (next(Cache.MonsterEspSlots) ~= nil) then
			clearEspTable(Cache.MonsterEspSlots);
		end
		return;
	end
	local monsters = getMonsterStatus();
	local seen = {};
	for _, m in ipairs(monsters) do
		seen[m['model']] = true;
		local slot = Cache['MonsterEspSlots'][m['model']];
		if not slot then
			slot = {[LUAOBFUSACTOR_DECRYPT_STR_0("\3\174\172\22\243", "\177\111\207\206\115\159\136\140")]=makeDrawing(LUAOBFUSACTOR_DECRYPT_STR_0("\49\140\8\0", "\63\101\233\112\116\180\47")),[LUAOBFUSACTOR_DECRYPT_STR_0("\203\50\234\26\244\63\196\51\249", "\86\163\91\141\114\152")]=Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\123\2\115\123\54\90\12\124\103", "\90\51\107\20\19"))};
			slot['highlight']['DepthMode'] = Enum['HighlightDepthMode']['AlwaysOnTop'];
			slot['highlight']['FillTransparency'] = 0.65;
			slot['highlight']['Adornee'] = m['model'];
			slot['highlight']['Parent'] = HighlightFolder;
			if slot['label'] then
				slot['label']['Size'] = 13;
				slot['label']['Center'] = true;
				slot['label']['Outline'] = true;
			end
			Cache['MonsterEspSlots'][m['model']] = slot;
		end
		local col = (m['sleeping'] and Color3.fromRGB(115, 220, 130)) or Color3.fromRGB(255, 65, 65);
		slot['highlight']['FillColor'] = col;
		slot['highlight']['OutlineColor'] = col;
		if (cam and slot['label']) then
			local pos, onScreen = cam:WorldToViewportPoint(m['pos'] + Vector3.new(0, 5, 0));
			if (onScreen and (pos['Z'] > 0)) then
				local dist = math.floor((m['pos'] - camPos)['Magnitude'] + 0.5);
				slot['label']['Color'] = col;
				slot['label']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\200\227\197\212\120\158\205\197\170\57\128", "\93\237\144\229\143"), tostring(m.name), (m['sleeping'] and LUAOBFUSACTOR_DECRYPT_STR_0("\38\218\213\60\59", "\38\117\150\144\121\107")) or LUAOBFUSACTOR_DECRYPT_STR_0("\12\140\207\17\8", "\90\77\219\142"), dist);
				slot['label']['Position'] = Vector2.new(pos.X, pos.Y);
				slot['label']['Visible'] = true;
			else
				slot['label']['Visible'] = false;
			end
		end
	end
	for obj, slot in pairs(Cache.MonsterEspSlots) do
		if not seen[obj] then
			clearSlot(slot);
			Cache['MonsterEspSlots'][obj] = nil;
		end
	end
end
local function updatePlayerEsp(cam, camPos)
	if not State['PlayerEsp'] then
		if (next(Cache.PlayerEspSlots) ~= nil) then
			clearEspTable(Cache.PlayerEspSlots);
		end
		return;
	end
	local seen = {};
	for _, plr in ipairs(Services['Players']:GetPlayers()) do
		if ((plr ~= LocalPlayer) and plr['Character']) then
			local root = plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\206\17\44\56\66\8\115\226\54\46\54\88\55\123\244\16", "\26\134\100\65\89\44\103"));
			if root then
				seen[plr] = true;
				local slot = Cache['PlayerEspSlots'][plr];
				if not slot then
					slot = {[LUAOBFUSACTOR_DECRYPT_STR_0("\253\226\50\38\168", "\196\145\131\80\67")]=makeDrawing(LUAOBFUSACTOR_DECRYPT_STR_0("\42\181\30\28", "\136\126\208\102\104\120")),[LUAOBFUSACTOR_DECRYPT_STR_0("\112\131\201\75\163\91\58\89\108", "\49\24\234\174\35\207\50\93")]=Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\36\251\250\128\125\5\245\245\156", "\17\108\146\157\232"))};
					slot['highlight']['DepthMode'] = Enum['HighlightDepthMode']['AlwaysOnTop'];
					slot['highlight']['FillTransparency'] = 0.7;
					slot['highlight']['FillColor'] = Color3.fromRGB(95, 195, 255);
					slot['highlight']['OutlineColor'] = Color3.fromRGB(255, 255, 255);
					slot['highlight']['Adornee'] = plr['Character'];
					slot['highlight']['Parent'] = HighlightFolder;
					if slot['label'] then
						slot['label']['Size'] = 13;
						slot['label']['Center'] = true;
						slot['label']['Outline'] = true;
						slot['label']['Color'] = Color3.fromRGB(160, 220, 255);
					end
					Cache['PlayerEspSlots'][plr] = slot;
				end
				if (cam and slot['label']) then
					local pos, onScreen = cam:WorldToViewportPoint(root['Position'] + Vector3.new(0, 3.5, 0));
					if (onScreen and (pos['Z'] > 0)) then
						local dist = math.floor((root['Position'] - camPos)['Magnitude'] + 0.5);
						slot['label']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\14\208\84\165\106\172\70\138", "\200\43\163\116\141\79"), plr['DisplayName'] or plr['Name'], dist);
						slot['label']['Position'] = Vector2.new(pos.X, pos.Y);
						slot['label']['Visible'] = true;
					else
						slot['label']['Visible'] = false;
					end
				end
			end
		end
	end
	for obj, slot in pairs(Cache.PlayerEspSlots) do
		if not seen[obj] then
			clearSlot(slot);
			Cache['PlayerEspSlots'][obj] = nil;
		end
	end
end
local function safeLobbyTeleport(targetName)
	local char, _, root = getMyCharacter();
	if not (char and root) then
		return;
	end
	local destPos = nil;
	if (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\146\47\125\179\188\251\247", "\131\223\86\93\227\208\148")) then
		local plot = getMyPlot();
		local bp = plot and plot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\193\68\165\179\13\185\226\81\179", "\213\131\37\214\214\125"));
		if bp then
			destPos = bp['Position'] + Vector3.new(0, 4, 0);
		end
	elseif (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\21\46\41\179\161\4\36\42\171\233", "\129\70\75\69\223")) then
		local b = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\100\196\252\253\116\252", "\143\38\171\147\137\28")) and Services['Workspace']['Booths']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\227\135\181\255", "\180\176\226\217\147\99\131"));
		if b then
			destPos = b:GetPivot()['Position'] + Vector3.new(0, 3, 5);
		end
	elseif (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\231\171\46\14\223\170\111\37\220\182\59\15", "\103\179\217\79")) then
		local b = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\104\184\19\193\73\159", "\195\42\215\124\181\33\236")) and Services['Workspace']['Booths']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\57\75\54\55\41\235", "\152\109\57\87\94\69"));
		if b then
			destPos = b:GetPivot()['Position'] + Vector3.new(0, 3, 5);
		end
	elseif (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\223\194\25\170\177\220\20\133\248\212\2\170\176\215", "\200\153\183\106\195\222\178\52")) then
		local f = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\20\246\134\62\93\83\61\237\137\49\90", "\58\82\131\232\93\41")) and Services['Workspace']['Functionals']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\165\66\195\28\82\49", "\95\227\55\176\117\61"));
		if f then
			destPos = f:GetPivot()['Position'] + Vector3.new(0, 3, 5);
		end
	elseif (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\43\127\37\78\235\61\112\55\89\170\22\125\38", "\203\120\30\67\43")) then
		destPos = Vector3.new(CONFIG.SafeStopX, CONFIG['GroundY'] + 3, 0);
	end
	if (destPos and (destPos['X'] >= CONFIG['SafeMinX'])) then
		root['AssemblyLinearVelocity'] = Vector3.new();
		char:PivotTo(CFrame.new(destPos));
	end
end
local window = HubUI.CreateHub({[LUAOBFUSACTOR_DECRYPT_STR_0("\214\36\64\234\247\240\40\72", "\185\145\69\45\143")]=LUAOBFUSACTOR_DECRYPT_STR_0("\175\9\22\170\202\143\95\56\230\236\143\11", "\188\234\127\121\198"),[LUAOBFUSACTOR_DECRYPT_STR_0("\31\51\30\134\11\58\28\145\44", "\227\88\82\115")]=LUAOBFUSACTOR_DECRYPT_STR_0("\102\9\181\171\20\118\3\62\250\151\7\103", "\19\35\127\218\199\98"),[LUAOBFUSACTOR_DECRYPT_STR_0("\42\254\24\241\21\244\4", "\130\124\155\106")]=LUAOBFUSACTOR_DECRYPT_STR_0("\132\133\166", "\223\181\171\150\207\195\150\28"),[LUAOBFUSACTOR_DECRYPT_STR_0("\120\53\228\169\5\73\17\230\183", "\105\44\90\131\206")]=Enum['KeyCode']['RightShift'],[LUAOBFUSACTOR_DECRYPT_STR_0("\216\245\187\151\9\51\250", "\94\159\128\210\217\104")]=LUAOBFUSACTOR_DECRYPT_STR_0("\115\240\3\178\81\102\209\111\82\222\19\182", "\26\48\153\102\223\63\31\153")});
if not window then
	pcall(function()
		HighlightFolder:Destroy();
	end);
	return;
end
local tabFarm = window:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\36\65\255\254", "\147\98\32\141"), "F");
local cardFruits = window:CreateModuleCard(tabFarm, {[LUAOBFUSACTOR_DECRYPT_STR_0("\54\66\238\207", "\43\120\35\131\170\102\54")]=LUAOBFUSACTOR_DECRYPT_STR_0("\117\19\147\185\229\147\139\88\10\130\181\177\240\162\70\19\142\162\182", "\228\52\102\231\214\197\208"),[LUAOBFUSACTOR_DECRYPT_STR_0("\58\229\102\201", "\182\126\128\21\170\138\235\121")]=LUAOBFUSACTOR_DECRYPT_STR_0("\167\223\50\239\146\83\32\7\159\210\60\232\129\83\57\8\203\207\59\234\137\16\59\3\143\154\47\233\136\22\35\70\205\154\56\233\136\0\36\3\153\154\49\233\130\20\53", "\102\235\186\85\134\230\115\80"),[LUAOBFUSACTOR_DECRYPT_STR_0("\127\13\45\108\101\221\54\84\4", "\66\55\108\94\63\18\180")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\60\140\150\4\51\88\0\152\150", "\57\116\237\229\87\71")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\131\191\228\243\126\239\75\153\165\236\243\98\253", "\39\202\209\141\135\23\142")]=LUAOBFUSACTOR_DECRYPT_STR_0("\214\55\5\15", "\152\159\83\105\106\82"),[LUAOBFUSACTOR_DECRYPT_STR_0("\168\200\88\230\192\93\141\233\95", "\60\225\166\49\146\169")]=State['AutoCollectFruits'],[LUAOBFUSACTOR_DECRYPT_STR_0("\10\6\63\43\15\3\42\26", "\103\79\126\79\74\97")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\149\113\240\123\95\20\189\122\215", "\122\218\31\179\19\62")]=function(v)
	State['AutoCollectFruits'] = v;
	if not v then
		setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\154\210\193\196", "\37\211\182\173\161\169\193"));
	end
end});
Cache['StatusLabel'] = cardFruits;
cardFruits:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\218\51\67\153\14\105\172\254\46\13\235\41\105\176\227\35", "\217\151\90\45\185\72\27"), CONFIG.RarityNames, State.MinFruitRarityIdx, function(idx)
	State['MinFruitRarityIdx'] = idx or 1;
end);
cardFruits:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\229\125\244\6\22\247\107\226\23\88\131\81\232\4\83\206\121\233\6", "\54\163\28\135\114"), State.UseTween, function(v)
	State['UseTween'] = v;
end);
cardFruits:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\27\207\88\131\66\63\31\212\79\142\74\63\14\201\72\139\90\108", "\31\72\187\61\226\46"), State.CollectWorldFruits, function(v)
	State['CollectWorldFruits'] = v;
end);
cardFruits:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\243\3\81\193\72\112\37\207\70\101\192\82\119\48\208", "\68\163\102\35\178\39\30"), State.CollectPersonalFruits, function(v)
	State['CollectPersonalFruits'] = v;
end);
cardFruits:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\159\102\213\206\7\245\162\6\191\123\223\135\46\186\141\2\170\117\200\212", "\113\222\16\186\167\99\213\227"), State.AvoidAwakeMonsters, function(v)
	State['AvoidAwakeMonsters'] = v;
end);
local cardTreadmill = window:CreateModuleCard(tabFarm, {[LUAOBFUSACTOR_DECRYPT_STR_0("\0\15\246\243", "\150\78\110\155")]=LUAOBFUSACTOR_DECRYPT_STR_0("\177\215\34\224\160\19\182\76\137\133\97\161\151\14\186\69\129", "\32\229\165\71\129\196\126\223"),[LUAOBFUSACTOR_DECRYPT_STR_0("\231\140\215\130", "\181\163\233\164\225\225")]=LUAOBFUSACTOR_DECRYPT_STR_0("\113\158\42\120\16\191\44\114\81\143\51\126\92\135\114\55\114\132\49\100\68\203\17\101\82\152\126\49\16\184\46\114\85\143\28\120\92\159\45", "\23\48\235\94"),[LUAOBFUSACTOR_DECRYPT_STR_0("\84\219\203\110\64\58\198\127\210", "\178\28\186\184\61\55\83")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\225\213\87\61\252\10\240\192", "\149\164\173\39\92\146\110")]=true});
cardTreadmill:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\210\50\4\16\90\47\225\34\17\27\23\18\255\43", "\123\147\71\112\127\122"), State.AutoTreadmill, function(v)
	State['AutoTreadmill'] = v;
end);
cardTreadmill:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\237\216\150\126\6\239\193\131\120\75\140\239\141\126\85\216\141\173\99\68\223\141\202\87\84\201\200\203", "\38\172\173\226\17"), State.AutoClaimOrbs, function(v)
	State['AutoClaimOrbs'] = v;
end);
cardTreadmill:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\108\4\56\224\13\50\32\238\68\28\108\220\93\20\41\235\111\30\32\251", "\143\45\113\76"), State.AutoClaimSpeedBolt, function(v)
	State['AutoClaimSpeedBolt'] = v;
end);
local tabPets = window:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\136\189\8\47", "\92\216\216\124"), "P");
local cardPetCare = window:CreateModuleCard(tabPets, {[LUAOBFUSACTOR_DECRYPT_STR_0("\117\51\161\69", "\157\59\82\204\32")]=LUAOBFUSACTOR_DECRYPT_STR_0("\30\59\230\254\165\170\246\167\55\50\245\255\169\172\147\147\57\60\234\255\250", "\209\88\94\131\154\137\138\179"),[LUAOBFUSACTOR_DECRYPT_STR_0("\12\164\215\127", "\66\72\193\164\28\126\67\81")]=LUAOBFUSACTOR_DECRYPT_STR_0("\198\57\188\87\102\80\226\41\172\20\102\83\241\35\164\78\35\58\167\30\167\84\42\54\161\108\138\77\63", "\22\135\76\200\56\70"),[LUAOBFUSACTOR_DECRYPT_STR_0("\165\49\235\23\74\232\153\51\240", "\129\237\80\152\68\61")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\116\176\20\242\18\19\93\85", "\56\49\200\100\147\124\119")]=true});
cardPetCare:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\237\43\171\255\140\24\186\245\200\126\151\245\192\58\240\210\205\57\255\214\222\43\182\228\223", "\144\172\94\223"), State.AutoFeedPets, function(v)
	State['AutoFeedPets'] = v;
end);
cardPetCare:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\5\26\182\72\100\42\180\72\40\25\167\7\22\10\163\67\61\79\146\66\48\28", "\39\68\111\194"), State.AutoEvolvePets, function(v)
	State['AutoEvolvePets'] = v;
end);
cardPetCare:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\247\179\243\200\57\133\217\170\235\135\91\182\212\191", "\215\182\198\135\167\25"), State.AutoRollBaby, function(v)
	State['AutoRollBaby'] = v;
end);
cardPetCare:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\172\92\254\71\205\107\255\81\205\107\235\74\148", "\40\237\41\138"), State.AutoBuyBaby, function(v)
	State['AutoBuyBaby'] = v;
end);
local cardUpgrades = window:CreateModuleCard(tabPets, {[LUAOBFUSACTOR_DECRYPT_STR_0("\233\117\247\253", "\42\167\20\154\152")]=LUAOBFUSACTOR_DECRYPT_STR_0("\122\242\173\86\49\103\10\203\178\69\99\32\78\251\177", "\65\42\158\194\34\17"),[LUAOBFUSACTOR_DECRYPT_STR_0("\62\34\65\15", "\142\122\71\50\108\77\141\123")]=LUAOBFUSACTOR_DECRYPT_STR_0("\52\183\235\23\123\55\183\230\88\8\25\173\235\11\119\85\142\234\27\48\85\228\191\44\41\16\163\251\21\50\25\174", "\91\117\194\159\120"),[LUAOBFUSACTOR_DECRYPT_STR_0("\50\28\45\43\34\248\48\25\21", "\68\122\125\94\120\85\145")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\50\4\223\95\198\221\191\19", "\218\119\124\175\62\168\185")]=true});
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\132\229\92\203\229\192\68\197\166\245\8\230\160\227\92\132\149\245\92\215", "\164\197\144\40"), State.AutoPlaceBest, function(v)
	State['AutoPlaceBest'] = v;
end);
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\162\229\190\132\157\131\147\247\184\138\217\179\195\220\191\136\214", "\214\227\144\202\235\189"), State.AutoUpgradeLuck, function(v)
	State['AutoUpgradeLuck'] = v;
end);
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\204\176\147\116\80\134\67\59\255\164\131\126\80\135\65\57\236\161\138\114\28\191", "\92\141\197\231\27\112\211\51"), State.AutoUpgradeTreadmill, function(v)
	State['AutoUpgradeTreadmill'] = v;
end);
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\199\234\158\172\145\196\234\147\227\225\227\235\202\144\221\233\235", "\177\134\159\234\195"), State.AutoBuyPetSlot, function(v)
	State['AutoBuyPetSlot'] = v;
end);
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\156\254\43\175\137\158\231\62\169\196\253\196\57\166\197\180\229\58\224\234\188\248\55", "\169\221\139\95\192"), State.AutoClaimOfflineCash, function(v)
	State['AutoClaimOfflineCash'] = v;
end);
local tabVis = window:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\232\130\108\42\35\42\205", "\70\190\235\31\95\66"), "V");
local cardEsp = window:CreateModuleCard(tabVis, {[LUAOBFUSACTOR_DECRYPT_STR_0("\148\227\23\227", "\133\218\130\122\134")]=LUAOBFUSACTOR_DECRYPT_STR_0("\25\204\211\132\243\181\61\46\243\226\221\207", "\88\92\159\131\164\188\195"),[LUAOBFUSACTOR_DECRYPT_STR_0("\164\43\172\72", "\189\224\78\223\43\183\139")]=LUAOBFUSACTOR_DECRYPT_STR_0("\8\238\159\31\213\61\176\202\55\214\47\247\143\86\236\33\242\153\2\196\60\239\202\80\129\30\240\139\15\196\60\239", "\161\78\156\234\118"),[LUAOBFUSACTOR_DECRYPT_STR_0("\143\182\218\239\176\190\221\223\175", "\188\199\215\169")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\217\17\79\122\230\248\12\91", "\136\156\105\63\27")]=true});
cardEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\61\158\108\61\15\204\92\7\43", "\84\123\236\25"), State.FruitEsp, function(v)
	State['FruitEsp'] = v;
end);
cardEsp:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\213\184\154\87\129\188\254\203\152\22\190\188\228\146", "\213\144\235\202\119\204"), CONFIG.RarityNames, State.EspMinRarityIdx, function(idx)
	State['EspMinRarityIdx'] = idx or 1;
end);
cardEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\14\23\208\57\60\38\95\99\61\237\26\104\107\126\47\29\219\58\103\2\90\34\19\219\99", "\45\67\120\190\74\72\67"), State.MonsterEsp, function(v)
	State['MonsterEsp'] = v;
end);
cardEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\16\46\236\188\252\154\174\204\19\18", "\137\64\66\141\197\153\232\142"), State.PlayerEsp, function(v)
	State['PlayerEsp'] = v;
end);
local tabMove = window:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\46\223\52\163", "\232\99\176\66\198"), "M");
local cardMove = window:CreateModuleCard(tabMove, {[LUAOBFUSACTOR_DECRYPT_STR_0("\194\32\37\3", "\76\140\65\72\102\27\237\153")]=LUAOBFUSACTOR_DECRYPT_STR_0("\121\219\16\215\151\45\177\73\213\27\221\195\8\177\68\154\80\146\227\4\178\79\202\25\192\195\18", "\222\42\186\118\178\183\97"),[LUAOBFUSACTOR_DECRYPT_STR_0("\121\233\87\137", "\234\61\140\36")]=LUAOBFUSACTOR_DECRYPT_STR_0("\19\216\169\98\10\34\201\169\50\46\47\201\179\84\3\40\211\189\50\73\97\206\191\96\25\36\207\250\97\31\36\216\190\50\12\32\205", "\111\65\189\218\18"),[LUAOBFUSACTOR_DECRYPT_STR_0("\107\74\8\6\28\85\187\64\67", "\207\35\43\123\85\107\60")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\85\178\176\235\119\116\175\164", "\25\16\202\192\138")]=true});
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\201\220\168\231\167\180\202\202\161\233\233\188\202\234\158\198\233\187\189\255\162\247\170\252\180", "\148\157\171\205\130\201"), State.TweenMoveAssist, function(v)
	State['TweenMoveAssist'] = v;
end);
cardMove:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\23\195\113\44\223\182\14\193\120\61\216\230\47\221\113\59\145\179", "\150\67\180\20\73\177"), 120, 400, State.TweenSpeedMultPct, function(v)
	State['TweenSpeedMultPct'] = v;
end);
cardMove:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\185\15\31\72\131\88\56\66\131\13\9\13\190\8\31\72\137", "\45\237\120\122"), 5, 100, State.TweenBonusSpeed, function(v)
	State['TweenBonusSpeed'] = v;
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\224\233\174\39\228\248\167\41\211\168\141\58\210\250\176\37\211\237", "\76\183\136\194"), State.SpeedOverride, function(v)
	State['SpeedOverride'] = v;
end);
cardMove:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\77\231\233\51\99\95\17\127\226", "\116\26\134\133\88\48\47"), 16, 150, State.CustomWalkSpeed, function(v)
	State['CustomWalkSpeed'] = v;
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\61\205\161\233\173\50\10\206\224\200\184\117\23\213\224\201\188\106\94\242\176\225\184\118", "\18\126\161\192\132\221"), State.ClampLegitSpeed, function(v)
	State['ClampLegitSpeed'] = v;
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\118\38\168\13\88\86\60\171\68\124\74\37\190", "\54\63\72\206\100"), State.InfiniteJump, function(v)
	State['InfiniteJump'] = v;
end);
cardMove:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\252\92\73\127\245\116\218\77\31\58\200\98\136\105\73\117\241", "\27\168\57\37\26\133"), LUAOBFUSACTOR_DECRYPT_STR_0("\10\165", "\183\77\202\28\200"), function()
	safeLobbyTeleport(LUAOBFUSACTOR_DECRYPT_STR_0("\58\42\201\56\27\60\157", "\104\119\83\233"));
end);
cardMove:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\193\253\43\39\83\250\234\51\120\3\198\249\33\39\3\208\246\51\48\66\251\251\34", "\35\149\152\71\66"), LUAOBFUSACTOR_DECRYPT_STR_0("\62\231", "\90\121\136\34\208"), function()
	safeLobbyTeleport(LUAOBFUSACTOR_DECRYPT_STR_0("\244\15\83\27\135\43\91\10\213\15\91\29\194", "\126\167\110\53"));
end);
cardMove:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\9\21\34\253\204\48\47\4\116\184\239\58\49\28\110\218\211\48\41\24", "\95\93\112\78\152\188"), LUAOBFUSACTOR_DECRYPT_STR_0("\230\250", "\178\161\149\229\117\132\222"), function()
	safeLobbyTeleport(LUAOBFUSACTOR_DECRYPT_STR_0("\187\222\209\160\225\52\169\44\156\211", "\67\232\187\189\204\193\118\198"));
end);
cardMove:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\191\43\185\37\43\13\253\159\116\245\6\46\17\230\132\32\245\13\58\1\231\130\32\176", "\143\235\78\213\64\91\98"), LUAOBFUSACTOR_DECRYPT_STR_0("\170\71", "\214\237\40\228\137\16"), function()
	safeLobbyTeleport(LUAOBFUSACTOR_DECRYPT_STR_0("\163\246\252\208\12\168\197\206\238\218\11\175\139\230", "\198\229\131\143\185\99"));
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\121\133\172\118\17\163\188\123\84\158\232\67\84\152\187\51\25\170\152\64\24", "\19\49\236\200"), State.HideOtherPets, function(v)
	State['HideOtherPets'] = v;
	fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\203\39\242\182\240\191\205\50\226\163\237\180\249", "\218\158\87\150\215\132"), LUAOBFUSACTOR_DECRYPT_STR_0("\205\23\220\245\25\54\197\254\12\233\231\34\49", "\173\155\126\185\130\86\66"), not v);
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\196\168\174\206\197\205\195\141", "\140\133\198\218\167\232"), State.AntiAfk, function(v)
	State['AntiAfk'] = v;
end);
table.insert(State.Connections, Services['RunService']['RenderStepped']:Connect(function()
	if State['Unloaded'] then
		return;
	end
	local cam = Services['Workspace']['CurrentCamera'];
	local camPos = (cam and cam['CFrame']['Position']) or Vector3.new();
	updateFruitEsp(cam, camPos);
	updateMonsterEsp(cam, camPos);
	updatePlayerEsp(cam, camPos);
end));
table.insert(State.Connections, Services['RunService']['Heartbeat']:Connect(function(dt)
	if State['Unloaded'] then
		return;
	end
	local now = os.clock();
	applyWalkSpeed();
	stepManualTween(dt);
	stepAutoCollectFruits(now, dt);
	stepAutoTreadmill(now, dt);
	stepBoosts(now);
	stepPetsAndPlot(now);
end));
table.insert(State.Connections, Services['UserInputService']['JumpRequest']:Connect(function()
	if (State['Unloaded'] or not State['InfiniteJump']) then
		return;
	end
	local _, hum = getMyCharacter();
	if hum then
		hum:ChangeState(Enum['HumanoidStateType'].Jumping);
	end
end));
table.insert(State.Connections, LocalPlayer['Idled']:Connect(function()
	if (State['Unloaded'] or not State['AntiAfk']) then
		return;
	end
	if Services['VirtualUser'] then
		pcall(function()
			Services['VirtualUser']:CaptureController();
			Services['VirtualUser']:ClickButton2(Vector2.new());
		end);
	end
end));
local function unloadAll()
	if State['Unloaded'] then
		return;
	end
	State['Unloaded'] = true;
	State['SpeedOverride'] = false;
	State['FruitEsp'] = false;
	State['MonsterEsp'] = false;
	State['PlayerEsp'] = false;
	for _, conn in ipairs(State.Connections) do
		pcall(function()
			conn:Disconnect();
		end);
	end
	table.clear(State.Connections);
	clearEspTable(Cache.FruitEspSlots);
	clearEspTable(Cache.MonsterEspSlots);
	clearEspTable(Cache.PlayerEspSlots);
	pcall(function()
		HighlightFolder:Destroy();
	end);
	if Cache['DefaultWalkSpeed'] then
		local _, hum = getMyCharacter();
		if hum then
			hum['WalkSpeed'] = Cache['DefaultWalkSpeed'];
		end
		Cache['DefaultWalkSpeed'] = nil;
	end
	if (env['__CiemnyEvolveAPetUnload'] == unloadAll) then
		env['__CiemnyEvolveAPetUnload'] = nil;
	end
end
env['__CiemnyEvolveAPetUnload'] = unloadAll;
window:OnUnload(unloadAll);
