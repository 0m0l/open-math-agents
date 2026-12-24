import OMAReductions.R_oeis_a257230_R1_H2_R1_H2_R1

-- Bracket the product of consecutive integers by a short prime interval.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < i*(i+1) ∧ i*(i+1) < q ∧ q-p < i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases161 (i : ℕ) (lo : 161 ≤ i) (hi : i ≤ 175) : Row i := by
  interval_cases i
  · exact ⟨26053, 26083, by norm_num⟩
  · exact ⟨26399, 26407, by norm_num⟩
  · exact ⟨26731, 26737, by norm_num⟩
  · exact ⟨27059, 27061, by norm_num⟩
  · exact ⟨27367, 27397, by norm_num⟩
  · exact ⟨27701, 27733, by norm_num⟩
  · exact ⟨28051, 28057, by norm_num⟩
  · exact ⟨28387, 28393, by norm_num⟩
  · exact ⟨28729, 28751, by norm_num⟩
  · exact ⟨29063, 29077, by norm_num⟩
  · exact ⟨29411, 29423, by norm_num⟩
  · exact ⟨29753, 29759, by norm_num⟩
  · exact ⟨30097, 30103, by norm_num⟩
  · exact ⟨30449, 30467, by norm_num⟩
  · exact ⟨30781, 30803, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases176 (i : ℕ) (lo : 176 ≤ i) (hi : i ≤ 190) : Row i := by
  interval_cases i
  · exact ⟨31151, 31153, by norm_num⟩
  · exact ⟨31489, 31511, by norm_num⟩
  · exact ⟨31859, 31873, by norm_num⟩
  · exact ⟨32213, 32233, by norm_num⟩
  · exact ⟨32579, 32587, by norm_num⟩
  · exact ⟨32941, 32957, by norm_num⟩
  · exact ⟨33301, 33311, by norm_num⟩
  · exact ⟨33647, 33679, by norm_num⟩
  · exact ⟨34039, 34057, by norm_num⟩
  · exact ⟨34403, 34421, by norm_num⟩
  · exact ⟨34781, 34807, by norm_num⟩
  · exact ⟨35153, 35159, by norm_num⟩
  · exact ⟨35531, 35533, by norm_num⟩
  · exact ⟨35899, 35911, by norm_num⟩
  · exact ⟨36277, 36293, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases191 (i : ℕ) (lo : 191 ≤ i) (hi : i ≤ 205) : Row i := by
  interval_cases i
  · exact ⟨36671, 36677, by norm_num⟩
  · exact ⟨37049, 37057, by norm_num⟩
  · exact ⟨37441, 37447, by norm_num⟩
  · exact ⟨37813, 37831, by norm_num⟩
  · exact ⟨38219, 38231, by norm_num⟩
  · exact ⟨38611, 38629, by norm_num⟩
  · exact ⟨38993, 39019, by norm_num⟩
  · exact ⟨39397, 39409, by norm_num⟩
  · exact ⟨39799, 39821, by norm_num⟩
  · exact ⟨40193, 40213, by norm_num⟩
  · exact ⟨40597, 40609, by norm_num⟩
  · exact ⟨40993, 41011, by norm_num⟩
  · exact ⟨41411, 41413, by norm_num⟩
  · exact ⟨41813, 41843, by norm_num⟩
  · exact ⟨42227, 42239, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases206 (i : ℕ) (lo : 206 ≤ i) (hi : i ≤ 220) : Row i := by
  interval_cases i
  · exact ⟨42641, 42643, by norm_num⟩
  · exact ⟨43051, 43063, by norm_num⟩
  · exact ⟨43457, 43481, by norm_num⟩
  · exact ⟨43889, 43891, by norm_num⟩
  · exact ⟨44293, 44351, by norm_num⟩
  · exact ⟨44729, 44741, by norm_num⟩
  · exact ⟨45139, 45161, by norm_num⟩
  · exact ⟨45569, 45587, by norm_num⟩
  · exact ⟨45989, 46021, by norm_num⟩
  · exact ⟨46439, 46441, by norm_num⟩
  · exact ⟨46867, 46877, by norm_num⟩
  · exact ⟨47303, 47309, by norm_num⟩
  · exact ⟨47741, 47743, by norm_num⟩
  · exact ⟨48179, 48187, by norm_num⟩
  · exact ⟨48619, 48623, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases221 (i : ℕ) (lo : 221 ≤ i) (hi : i ≤ 235) : Row i := by
  interval_cases i
  · exact ⟨49057, 49069, by norm_num⟩
  · exact ⟨49499, 49523, by norm_num⟩
  · exact ⟨49943, 49957, by norm_num⟩
  · exact ⟨50387, 50411, by norm_num⟩
  · exact ⟨50849, 50857, by norm_num⟩
  · exact ⟨51287, 51307, by norm_num⟩
  · exact ⟨51749, 51767, by norm_num⟩
  · exact ⟨52201, 52223, by norm_num⟩
  · exact ⟨52667, 52673, by norm_num⟩
  · exact ⟨53129, 53147, by norm_num⟩
  · exact ⟨53591, 53593, by norm_num⟩
  · exact ⟨54049, 54059, by norm_num⟩
  · exact ⟨54521, 54539, by norm_num⟩
  · exact ⟨54983, 55001, by norm_num⟩
  · exact ⟨55457, 55469, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases236 (i : ℕ) (lo : 236 ≤ i) (hi : i ≤ 250) : Row i := by
  interval_cases i
  · exact ⟨55931, 55933, by norm_num⟩
  · exact ⟨56401, 56417, by norm_num⟩
  · exact ⟨56873, 56891, by norm_num⟩
  · exact ⟨57349, 57367, by norm_num⟩
  · exact ⟨57839, 57847, by norm_num⟩
  · exact ⟨58321, 58337, by norm_num⟩
  · exact ⟨58789, 58831, by norm_num⟩
  · exact ⟨59281, 59333, by norm_num⟩
  · exact ⟨59779, 59791, by norm_num⟩
  · exact ⟨60259, 60271, by norm_num⟩
  · exact ⟨60761, 60763, by norm_num⟩
  · exact ⟨61253, 61261, by norm_num⟩
  · exact ⟨61751, 61757, by norm_num⟩
  · exact ⟨62233, 62273, by norm_num⟩
  · exact ⟨62743, 62753, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases251 (i : ℕ) (lo : 251 ≤ i) (hi : i ≤ 265) : Row i := by
  interval_cases i
  · exact ⟨63247, 63277, by norm_num⟩
  · exact ⟨63743, 63761, by norm_num⟩
  · exact ⟨64237, 64271, by norm_num⟩
  · exact ⟨64763, 64781, by norm_num⟩
  · exact ⟨65269, 65287, by norm_num⟩
  · exact ⟨65789, 65809, by norm_num⟩
  · exact ⟨66301, 66337, by norm_num⟩
  · exact ⟨66821, 66841, by norm_num⟩
  · exact ⟨67339, 67343, by norm_num⟩
  · exact ⟨67853, 67867, by norm_num⟩
  · exact ⟨68371, 68389, by norm_num⟩
  · exact ⟨68903, 68909, by norm_num⟩
  · exact ⟨69431, 69439, by norm_num⟩
  · exact ⟨69959, 69991, by norm_num⟩
  · exact ⟨70489, 70501, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases266 (i : ℕ) (lo : 266 ≤ i) (hi : i ≤ 280) : Row i := by
  interval_cases i
  · exact ⟨71011, 71023, by norm_num⟩
  · exact ⟨71551, 71563, by norm_num⟩
  · exact ⟨72091, 72101, by norm_num⟩
  · exact ⟨72623, 72643, by norm_num⟩
  · exact ⟨73141, 73181, by norm_num⟩
  · exact ⟨73709, 73721, by norm_num⟩
  · exact ⟨74231, 74257, by norm_num⟩
  · exact ⟨74797, 74821, by norm_num⟩
  · exact ⟨75347, 75353, by norm_num⟩
  · exact ⟨75883, 75913, by norm_num⟩
  · exact ⟨76441, 76463, by norm_num⟩
  · exact ⟨77003, 77017, by norm_num⟩
  · exact ⟨77557, 77563, by norm_num⟩
  · exact ⟨78101, 78121, by norm_num⟩
  · exact ⟨78653, 78691, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases281 (i : ℕ) (lo : 281 ≤ i) (hi : i ≤ 295) : Row i := by
  interval_cases i
  · exact ⟨79241, 79259, by norm_num⟩
  · exact ⟨79801, 79811, by norm_num⟩
  · exact ⟨80369, 80387, by norm_num⟩
  · exact ⟨80933, 80953, by norm_num⟩
  · exact ⟨81509, 81517, by norm_num⟩
  · exact ⟨82073, 82129, by norm_num⟩
  · exact ⟨82651, 82657, by norm_num⟩
  · exact ⟨83231, 83233, by norm_num⟩
  · exact ⟨83791, 83813, by norm_num⟩
  · exact ⟨84389, 84391, by norm_num⟩
  · exact ⟨84967, 84977, by norm_num⟩
  · exact ⟨85549, 85571, by norm_num⟩
  · exact ⟨86137, 86143, by norm_num⟩
  · exact ⟨86729, 86743, by norm_num⟩
  · exact ⟨87317, 87323, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases296 (i : ℕ) (lo : 296 ≤ i) (hi : i ≤ 310) : Row i := by
  interval_cases i
  · exact ⟨87911, 87917, by norm_num⟩
  · exact ⟨88499, 88513, by norm_num⟩
  · exact ⟨89101, 89107, by norm_num⟩
  · exact ⟨89689, 89753, by norm_num⟩
  · exact ⟨90289, 90313, by norm_num⟩
  · exact ⟨90901, 90907, by norm_num⟩
  · exact ⟨91499, 91513, by norm_num⟩
  · exact ⟨92111, 92119, by norm_num⟩
  · exact ⟨92717, 92723, by norm_num⟩
  · exact ⟨93329, 93337, by norm_num⟩
  · exact ⟨93941, 93949, by norm_num⟩
  · exact ⟨94547, 94559, by norm_num⟩
  · exact ⟨95153, 95177, by norm_num⟩
  · exact ⟨95789, 95791, by norm_num⟩
  · exact ⟨96401, 96419, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases311 (i : ℕ) (lo : 311 ≤ i) (hi : i ≤ 325) : Row i := by
  interval_cases i
  · exact ⟨97021, 97039, by norm_num⟩
  · exact ⟨97651, 97673, by norm_num⟩
  · exact ⟨98269, 98297, by norm_num⟩
  · exact ⟨98909, 98911, by norm_num⟩
  · exact ⟨99529, 99551, by norm_num⟩
  · exact ⟨100169, 100183, by norm_num⟩
  · exact ⟨100801, 100811, by norm_num⟩
  · exact ⟨101429, 101449, by norm_num⟩
  · exact ⟨102079, 102101, by norm_num⟩
  · exact ⟨102701, 102761, by norm_num⟩
  · exact ⟨103357, 103387, by norm_num⟩
  · exact ⟨104003, 104009, by norm_num⟩
  · exact ⟨104651, 104659, by norm_num⟩
  · exact ⟨105277, 105319, by norm_num⟩
  · exact ⟨105943, 105953, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases326 (i : ℕ) (lo : 326 ≤ i) (hi : i ≤ 340) : Row i := by
  interval_cases i
  · exact ⟨106591, 106619, by norm_num⟩
  · exact ⟨107251, 107269, by norm_num⟩
  · exact ⟨107903, 107923, by norm_num⟩
  · exact ⟨108557, 108571, by norm_num⟩
  · exact ⟨109229, 109253, by norm_num⟩
  · exact ⟨109891, 109897, by norm_num⟩
  · exact ⟨110543, 110557, by norm_num⟩
  · exact ⟨111217, 111227, by norm_num⟩
  · exact ⟨111871, 111893, by norm_num⟩
  · exact ⟨112559, 112571, by norm_num⟩
  · exact ⟨113227, 113233, by norm_num⟩
  · exact ⟨113903, 113909, by norm_num⟩
  · exact ⟨114577, 114593, by norm_num⟩
  · exact ⟨115259, 115279, by norm_num⟩
  · exact ⟨115933, 115963, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases341 (i : ℕ) (lo : 341 ≤ i) (hi : i ≤ 355) : Row i := by
  interval_cases i
  · exact ⟨116593, 116639, by norm_num⟩
  · exact ⟨117281, 117307, by norm_num⟩
  · exact ⟨117991, 118033, by norm_num⟩
  · exact ⟨118673, 118681, by norm_num⟩
  · exact ⟨119363, 119389, by norm_num⟩
  · exact ⟨120049, 120067, by norm_num⟩
  · exact ⟨120749, 120763, by norm_num⟩
  · exact ⟨121447, 121453, by norm_num⟩
  · exact ⟨122149, 122167, by norm_num⟩
  · exact ⟨122849, 122861, by norm_num⟩
  · exact ⟨123551, 123553, by norm_num⟩
  · exact ⟨124249, 124277, by norm_num⟩
  · exact ⟨124951, 124979, by norm_num⟩
  · exact ⟨125669, 125683, by norm_num⟩
  · exact ⟨126359, 126397, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases356 (i : ℕ) (lo : 356 ≤ i) (hi : i ≤ 370) : Row i := by
  interval_cases i
  · exact ⟨127081, 127103, by norm_num⟩
  · exact ⟨127781, 127807, by norm_num⟩
  · exact ⟨128521, 128549, by norm_num⟩
  · exact ⟨129229, 129263, by norm_num⟩
  · exact ⟨129959, 129967, by norm_num⟩
  · exact ⟨130681, 130687, by norm_num⟩
  · exact ⟨131381, 131413, by norm_num⟩
  · exact ⟨132113, 132137, by norm_num⟩
  · exact ⟨132859, 132863, by norm_num⟩
  · exact ⟨133583, 133597, by norm_num⟩
  · exact ⟨134293, 134327, by norm_num⟩
  · exact ⟨135049, 135059, by norm_num⟩
  · exact ⟨135787, 135799, by norm_num⟩
  · exact ⟨136523, 136531, by norm_num⟩
  · exact ⟨137251, 137273, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases371 (i : ℕ) (lo : 371 ≤ i) (hi : i ≤ 385) : Row i := by
  interval_cases i
  · exact ⟨138007, 138041, by norm_num⟩
  · exact ⟨138739, 138763, by norm_num⟩
  · exact ⟨139501, 139511, by norm_num⟩
  · exact ⟨140249, 140263, by norm_num⟩
  · exact ⟨140989, 141023, by norm_num⟩
  · exact ⟨141731, 141761, by norm_num⟩
  · exact ⟨142501, 142529, by norm_num⟩
  · exact ⟨143261, 143263, by norm_num⟩
  · exact ⟨144013, 144031, by norm_num⟩
  · exact ⟨144779, 144791, by norm_num⟩
  · exact ⟨145531, 145543, by norm_num⟩
  · exact ⟨146299, 146309, by norm_num⟩
  · exact ⟨147047, 147073, by norm_num⟩
  · exact ⟨147827, 147853, by norm_num⟩
  · exact ⟨148609, 148627, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases386 (i : ℕ) (lo : 386 ≤ i) (hi : i ≤ 400) : Row i := by
  interval_cases i
  · exact ⟨149381, 149393, by norm_num⟩
  · exact ⟨150151, 150169, by norm_num⟩
  · exact ⟨150929, 150959, by norm_num⟩
  · exact ⟨151703, 151717, by norm_num⟩
  · exact ⟨152461, 152501, by norm_num⟩
  · exact ⟨153271, 153277, by norm_num⟩
  · exact ⟨154043, 154057, by norm_num⟩
  · exact ⟨154841, 154849, by norm_num⟩
  · exact ⟨155627, 155653, by norm_num⟩
  · exact ⟨156419, 156421, by norm_num⟩
  · exact ⟨157211, 157217, by norm_num⟩
  · exact ⟨158003, 158009, by norm_num⟩
  · exact ⟨158791, 158803, by norm_num⟩
  · exact ⟨159589, 159617, by norm_num⟩
  · exact ⟨160397, 160403, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases401 (i : ℕ) (lo : 401 ≤ i) (hi : i ≤ 415) : Row i := by
  interval_cases i
  · exact ⟨161201, 161221, by norm_num⟩
  · exact ⟨161999, 162007, by norm_num⟩
  · exact ⟨162791, 162821, by norm_num⟩
  · exact ⟨163613, 163621, by norm_num⟩
  · exact ⟨164429, 164431, by norm_num⟩
  · exact ⟨165233, 165247, by norm_num⟩
  · exact ⟨166043, 166063, by norm_num⟩
  · exact ⟨166871, 166909, by norm_num⟩
  · exact ⟨167683, 167711, by norm_num⟩
  · exact ⟨168499, 168523, by norm_num⟩
  · exact ⟨169327, 169339, by norm_num⟩
  · exact ⟨170141, 170167, by norm_num⟩
  · exact ⟨170971, 171007, by norm_num⟩
  · exact ⟨171803, 171811, by norm_num⟩
  · exact ⟨172633, 172643, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases416 (i : ℕ) (lo : 416 ≤ i) (hi : i ≤ 430) : Row i := by
  interval_cases i
  · exact ⟨173431, 173473, by norm_num⟩
  · exact ⟨174299, 174311, by norm_num⟩
  · exact ⟨175141, 175211, by norm_num⟩
  · exact ⟨175979, 175991, by norm_num⟩
  · exact ⟨176819, 176849, by norm_num⟩
  · exact ⟨177647, 177677, by norm_num⟩
  · exact ⟨178501, 178513, by norm_num⟩
  · exact ⟨179351, 179357, by norm_num⟩
  · exact ⟨180181, 180211, by norm_num⟩
  · exact ⟨181039, 181061, by norm_num⟩
  · exact ⟨181891, 181903, by norm_num⟩
  · exact ⟨182747, 182773, by norm_num⟩
  · exact ⟨183611, 183637, by norm_num⟩
  · exact ⟨184463, 184477, by norm_num⟩
  · exact ⟨185327, 185359, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases431 (i : ℕ) (lo : 431 ≤ i) (hi : i ≤ 445) : Row i := by
  interval_cases i
  · exact ⟨186191, 186211, by norm_num⟩
  · exact ⟨187049, 187067, by norm_num⟩
  · exact ⟨187921, 187927, by norm_num⟩
  · exact ⟨188779, 188791, by norm_num⟩
  · exact ⟨189653, 189661, by norm_num⟩
  · exact ⟨190529, 190537, by norm_num⟩
  · exact ⟨191353, 191413, by norm_num⟩
  · exact ⟨192271, 192307, by norm_num⟩
  · exact ⟨193153, 193163, by norm_num⟩
  · exact ⟨194027, 194057, by norm_num⟩
  · exact ⟨194917, 194933, by norm_num⟩
  · exact ⟨195791, 195809, by norm_num⟩
  · exact ⟨196687, 196699, by norm_num⟩
  · exact ⟨197573, 197597, by norm_num⟩
  · exact ⟨198469, 198479, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases446 (i : ℕ) (lo : 446 ≤ i) (hi : i ≤ 460) : Row i := by
  interval_cases i
  · exact ⟨199357, 199373, by norm_num⟩
  · exact ⟨200237, 200257, by norm_num⟩
  · exact ⟨201151, 201163, by norm_num⟩
  · exact ⟨202049, 202061, by norm_num⟩
  · exact ⟨202949, 202967, by norm_num⟩
  · exact ⟨203843, 203857, by norm_num⟩
  · exact ⟨204751, 204781, by norm_num⟩
  · exact ⟨205661, 205663, by norm_num⟩
  · exact ⟨206551, 206593, by norm_num⟩
  · exact ⟨207479, 207481, by norm_num⟩
  · exact ⟨208391, 208393, by norm_num⟩
  · exact ⟨209299, 209311, by norm_num⟩
  · exact ⟨210209, 210229, by norm_num⟩
  · exact ⟨211129, 211151, by norm_num⟩
  · exact ⟨212057, 212081, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 161 ≤ i) (hi : i ≤ 460) : Row i := by
  by_cases hb161 : i ≤ 175
  · exact cases161 i (by omega) hb161
  by_cases hb176 : i ≤ 190
  · exact cases176 i (by omega) hb176
  by_cases hb191 : i ≤ 205
  · exact cases191 i (by omega) hb191
  by_cases hb206 : i ≤ 220
  · exact cases206 i (by omega) hb206
  by_cases hb221 : i ≤ 235
  · exact cases221 i (by omega) hb221
  by_cases hb236 : i ≤ 250
  · exact cases236 i (by omega) hb236
  by_cases hb251 : i ≤ 265
  · exact cases251 i (by omega) hb251
  by_cases hb266 : i ≤ 280
  · exact cases266 i (by omega) hb266
  by_cases hb281 : i ≤ 295
  · exact cases281 i (by omega) hb281
  by_cases hb296 : i ≤ 310
  · exact cases296 i (by omega) hb296
  by_cases hb311 : i ≤ 325
  · exact cases311 i (by omega) hb311
  by_cases hb326 : i ≤ 340
  · exact cases326 i (by omega) hb326
  by_cases hb341 : i ≤ 355
  · exact cases341 i (by omega) hb341
  by_cases hb356 : i ≤ 370
  · exact cases356 i (by omega) hb356
  by_cases hb371 : i ≤ 385
  · exact cases371 i (by omega) hb371
  by_cases hb386 : i ≤ 400
  · exact cases386 i (by omega) hb386
  by_cases hb401 : i ≤ 415
  · exact cases401 i (by omega) hb401
  by_cases hb416 : i ≤ 430
  · exact cases416 i (by omega) hb416
  by_cases hb431 : i ≤ 445
  · exact cases431 i (by omega) hb431
  exact cases446 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a257230_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
