import OMAReductions.R_oeis_a242441_R1
set_option maxRecDepth 8192 in
section
set_option maxHeartbeats 1600000 in
section


/-!
Certificat des cas finis de la conjecture A242441 d'OEIS.
La réduction de @perturbedmuffin isole les 61 exceptions jusqu'à 1848.
Pour chaque autre entier, on certifie un couple (k,p). Pour les exceptions,
si k n'est pas inversible aucune solution n'est possible. Sinon un seul
résidu p est possible et le vérificateur établit qu'il n'est pas premier.
-/
namespace A242441Certificate

private def listed : List ℕ :=
  [1,2,3,4,5,6,8,10,12,15,16,18,20,21,24,28,30,32,39,40,48,50,56,60,63,
   70,72,80,88,102,110,112,120,126,156,168,204,213,220,232,240,252,272,273,280,
   312,372,378,408,520,527,546,760,765,780,813,840,968,1320,1715,1848]

private def candidate (n k : ℕ) : ℕ := ((Nat.gcdA (k^2) n) % (n : ℤ)).toNat


private def quickPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt + 1)).all fun k => decide (k < 2 ∨ ¬ k ∣ p)

private theorem quickPrime_iff (p : ℕ) : quickPrime p = true ↔ p.Prime := by
  rw [quickPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun k hk hs => ?_⟩
    have v := of_decide_eq_true (h k (List.mem_range.mpr (by omega)))
    exact v.resolve_left (by omega)
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun k hk => ?_⟩
    apply decide_eq_true
    have := List.mem_range.mp hk
    by_cases hsmall : k < 2
    · exact Or.inl hsmall
    · exact Or.inr (h k (by omega) (by omega))

local instance (priority := 2000) (p : ℕ) : Decidable p.Prime :=
  decidable_of_iff (quickPrime p = true) (quickPrime_iff p)

private def obstruction (n k : ℕ) : Bool :=
  let c := candidate n k
  decide (k = 0 ∨ n ≤ k^2 ∨ 1 < k.gcd n ∨
    (c < n ∧ c*k^2 ≡ 1 [MOD n] ∧ ¬ c.Prime))


private def hasPair (n : ℕ) : Prop :=
  ∃ k p : ℕ, 0 < k ∧ k^2 < n ∧ p.Prime ∧ p < n ∧ k^2*p ≡ 1 [MOD n]

private def test (n e : ℕ) : Bool :=
  if e=0 then decide (n ∈ listed) && (List.range 43).all (obstruction n)
  else
    let k := e/2048
    let p := e%2048
    decide (n ∉ listed ∧ 0 < k ∧ k^2 < n ∧ p < n ∧ k^2*p ≡ 1 [MOD n] ∧ p.Prime)

private def checkFrom (n : ℕ) : List ℕ → Bool
  | [] => true
  | e :: tail => test n e && checkFrom (n+1) tail

private theorem invertible_of_solution {n k p : ℕ} (h : k^2*p ≡ 1 [MOD n]) :
    ¬ 1 < k.gcd n := by
  intro hg
  have hdiv : k.gcd n ∣ k^2*p := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left k n) k) p
  have hzero := Nat.modEq_zero_iff_dvd.mpr hdiv
  have hone := (h.of_dvd (Nat.gcd_dvd_right k n)).symm.trans hzero
  have g1 := Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp hone)
  omega

private theorem only_candidate {n k p c : ℕ} (hp : p < n) (hc : c < n)
    (hh : k^2*p ≡ 1 [MOD n]) (hi : c*k^2 ≡ 1 [MOD n]) : p = c := by
  have h₁ : (c*k^2)*p ≡ p [MOD n] := by simpa using hi.mul_right p
  have h₂ : (c*k^2)*p ≡ c [MOD n] := by simpa [mul_assoc] using hh.mul_left c
  have h₃ := h₁.symm.trans h₂
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hc] using h₃


private theorem single_sound {n e : ℕ} (hn : n ≤ 1848) (h : test n e = true) :
    (¬ hasPair n ↔ n ∈ listed) := by
  by_cases h0 : e=0
  · rw [test, if_pos h0, Bool.and_eq_true] at h
    have hn' := of_decide_eq_true h.1
    refine ⟨fun _ => hn', ?_⟩
    rintro _ ⟨k,p,hk,hkn,hpp,hpn,hm⟩
    have hbound : k < 43 := by
      by_contra! hbig
      nlinarith [Nat.mul_self_le_mul_self hbig]
    have hh := List.all_eq_true.mp h.2 k (List.mem_range.mpr hbound)
    unfold obstruction at hh
    dsimp only at hh
    rcases of_decide_eq_true hh with h0 | hsq | hg | ⟨hc, hi, hcomp⟩
    · omega
    · omega
    · exact invertible_of_solution hm hg
    · exact hcomp (only_candidate hpn hc hm hi ▸ hpp)
  · rw [test, if_neg h0] at h
    change decide (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) = true at h
    obtain ⟨hn',hk,hkn,hpn,hm,hpp⟩ := of_decide_eq_true h
    have hp : hasPair n := ⟨_,_,hk,hkn,hpp,hpn,hm⟩
    exact ⟨fun hno => (hno hp).elim, fun hbad => (hn' hbad).elim⟩

private theorem chunk_sound (w : List ℕ) (s n : ℕ) (h : checkFrom s w = true)
    (hs : s ≤ n) (he : n < s+w.length) (hn : n ≤ 1848) : ¬ hasPair n ↔ n ∈ listed := by
  induction w generalizing s with
  | nil => simp at he; omega
  | cons e tail ih =>
    change (test s e && checkFrom (s+1) tail) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨ht,hr⟩ := h
    rcases eq_or_lt_of_le hs with rfl | hs
    · exact single_sound hn ht
    · apply ih (s+1) hr hs
      simp only [List.length_cons] at he
      omega

private def row0 : List ℕ := [0, 0, 0, 0, 0, 0, 4098, 0, 4103, 0, 4099, 0, 6147, 6155, 0, 0, 4109, 0, 4101, 0, 0, 6149, 8205, 0, 4115, 6147, 4103, 0, 6157, 0, 6151, 0]

private theorem verified0 : checkFrom 1 row0 = true := by decide +kernel

private def row1 : List ℕ := [8223, 6163, 8203, 10253, 8199, 6161, 0, 0, 4127, 10277, 4107, 6149, 8223, 6185, 8195, 0, 4133, 0, 4109, 6173, 10257, 10253, 8223, 0, 4139, 6157, 12329, 0, 14341, 6151, 0, 10281]

private theorem verified1 : checkFrom 33 row1 = true := by decide +kernel

private def row2 : List ℕ := [6173, 10277, 4113, 6197, 8205, 0, 12290, 0, 12359, 10243, 4115, 6161, 8245, 14379, 8197, 0, 4157, 6217, 6181, 10277, 6163, 6211, 10247, 0, 4163, 14415, 4119, 6185, 10307, 10319, 18493, 10313]

private theorem verified2 : checkFrom 65 row2 = true := by decide +kernel

private def row3 : List ℕ := [4169, 6155, 8223, 6233, 8211, 0, 6167, 14353, 4175, 6203, 12291, 10253, 6241, 0, 8199, 0, 16467, 10313, 4125, 6157, 10343, 14389, 6197, 0, 8245, 10323, 4127, 10245, 18503, 0, 6257, 10281]

private theorem verified3 : checkFrom 97 row3 = true := by decide +kernel

private def row4 : List ℕ := [4193, 6173, 8233, 10277, 18455, 10299, 16403, 18521, 4199, 10367, 6175, 6253, 8289, 6223, 10343, 14433, 4205, 14339, 4133, 18485, 12317, 22559, 14373, 6161, 8259, 6281, 14355, 0, 20491, 10259, 14349, 6233]

private theorem verified4 : checkFrom 129 row4 = true := by decide +kernel

private def row5 : List ℕ := [8343, 10253, 4137, 6217, 8223, 6181, 16491, 0, 4223, 6163, 4139, 18449, 12437, 10247, 8203, 6281, 22607, 14445, 10283, 22589, 10269, 22707, 8295, 6185, 4235, 10307, 4143, 10413, 16511, 18493, 10347, 22601]

private theorem verified5 : checkFrom 161 row5 = true := by decide +kernel

private def row6 : List ℕ := [6187, 6295, 8253, 6253, 8229, 10343, 20482, 6233, 4247, 10337, 20547, 0, 12419, 6167, 8205, 14353, 4253, 22679, 4149, 10257, 0, 10377, 14415, 14433, 4259, 6241, 22709, 0, 12331, 10391, 12319, 22665]

private theorem verified6 : checkFrom 193 row6 = true := by decide +kernel

private def row7 : List ℕ := [8403, 18605, 6245, 10313, 8235, 6323, 10277, 0, 20487, 10343, 4155, 14389, 8355, 6197, 30737, 0, 4277, 14499, 4157, 14341, 6253, 14577, 8331, 6337, 8301, 6283, 10481, 0, 14367, 6257, 14565, 10281]

private theorem verified7 : checkFrom 225 row7 = true := by decide +kernel

private def row8 : List ℕ := [4289, 10271, 22665, 6173, 22679, 6377, 16421, 14433, 4295, 10389, 4163, 6293, 14347, 22769, 6385, 0, 0, 6205, 12479, 22601, 16397, 6175, 8349, 0, 4307, 10319, 4167, 14365, 26823, 10343, 10263, 14577]

private theorem verified8 : checkFrom 257 row8 = true := by decide +kernel

private def row9 : List ℕ := [6401, 22679, 4169, 10497, 10451, 22805, 12329, 22665, 4319, 14409, 20483, 22709, 6211, 14373, 8211, 10313, 4325, 22571, 24689, 6281, 34955, 14355, 16661, 0, 8329, 18715, 4175, 6425, 18659, 10469, 6215, 18673]

private theorem verified9 : checkFrom 289 row9 = true := by decide +kernel

private def row10 : List ℕ := [4337, 6323, 8293, 10253, 8253, 10553, 10397, 6217, 10319, 14565, 4179, 6181, 8421, 26875, 6293, 35009, 12391, 6407, 20619, 14565, 10431, 14343, 8385, 14673, 8343, 10503, 12529, 10421, 12511, 26653, 10577, 6457]

private theorem verified10 : checkFrom 321 row10 = true := by decide +kernel

private def row11 : List ℕ := [6301, 22607, 4185, 6421, 8259, 6343, 26641, 22769, 4367, 10269, 14499, 10473, 8443, 14463, 8215, 6185, 4373, 22739, 16413, 0, 6227, 14565, 8403, 14689, 4379, 0, 6481, 14685, 10301, 10347, 18763, 14673]

private theorem verified11 : checkFrom 353 row11 = true := by decide +kernel

private def row12 : List ℕ := [16763, 6187, 4193, 14629, 6317, 14535, 22877, 34953, 10523, 10571, 12299, 14433, 6497, 30743, 22805, 6233, 14647, 10433, 4197, 10337, 16403, 18833, 6325, 0, 4403, 22589, 4199, 6373, 16455, 22877, 18473, 10473]

private theorem verified12 : checkFrom 385 row12 = true := by decide +kernel

private def row13 : List ℕ := [4409, 26671, 8323, 34925, 8271, 6191, 16655, 10257, 22809, 10649, 4203, 10377, 10343, 6383, 18581, 14433, 12709, 6337, 4205, 6241, 16623, 22709, 10521, 39313, 4427, 10629, 6341, 10613, 14445, 6491, 14409, 10473]

private theorem verified13 : checkFrom 417 row13 = true := by decide +kernel

private def row14 : List ℕ := [4433, 14685, 4209, 18605, 14373, 6245, 18623, 10313, 18511, 18743, 8565, 6553, 8509, 10277, 6247, 18833, 4445, 18875, 12301, 10577, 18791, 22629, 22637, 22961, 14587, 10259, 14685, 6197, 10469, 14775, 12461, 27033]

private theorem verified14 : checkFrom 449 row14 = true := by decide +kernel

private def row15 : List ℕ := [6251, 39151, 8343, 6413, 27043, 14703, 6577, 10689, 4463, 6253, 18529, 10673, 22911, 18493, 8223, 22569, 4469, 14397, 20485, 6533, 14745, 10481, 8475, 26961, 4475, 14367, 4223, 6257, 36875, 14565, 12359, 10281]

private theorem verified15 : checkFrom 481 row15 = true := by decide +kernel

private def row16 : List ℕ := [45339, 6601, 6373, 14673, 8289, 10613, 16457, 0, 24775, 14613, 4227, 6377, 27003, 18445, 0, 14433, 4493, 6203, 16691, 10389, 39163, 14445, 12719, 10433, 10283, 14347, 16763, 22769, 20691, 6385, 47453, 10697]

private theorem verified16 : checkFrom 513 row16 = true := by decide +kernel

private def row17 : List ℕ := [4505, 0, 4233, 6205, 8295, 14785, 12487, 22601, 16721, 6575, 4235, 10329, 8575, 10307, 14587, 18833, 4517, 22881, 14359, 14877, 43049, 10557, 10739, 10649, 18713, 14685, 6271, 10629, 14757, 10263, 18503, 22985]

private theorem verified17 : checkFrom 545 row17 = true := by decide +kernel

private def row18 : List ℕ := [4529, 6401, 8373, 14845, 8301, 10403, 29139, 10497, 4535, 6665, 10287, 10781, 6275, 26823, 8229, 10761, 12601, 10739, 4245, 14409, 14799, 10551, 8529, 35225, 8455, 6211, 4247, 14373, 6413, 10337, 14559, 10313]

private theorem verified18 : checkFrom 577 row18 = true := by decide +kernel

private def row19 : List ℕ := [4553, 18673, 8383, 22877, 24725, 14737, 22589, 6281, 4559, 26997, 8695, 18853, 22877, 14793, 6421, 14769, 6283, 6631, 4253, 6493, 10391, 22679, 10341, 6425, 8469, 18659, 24845, 10469, 22707, 6215, 10649, 6713]

private theorem verified19 : checkFrom 609 row19 = true := by decide +kernel

private def row20 : List ℕ := [8793, 26643, 10703, 10781, 14415, 6503, 28979, 10577, 4583, 14535, 4259, 10553, 8641, 10397, 8233, 6217, 23147, 10319, 6437, 14565, 16415, 10293, 8565, 18473, 4595, 10613, 4263, 14745, 47147, 6293, 20943, 10697]

private theorem verified20 : checkFrom 641 row20 = true := by decide +kernel

private def row21 : List ℕ := [8823, 14955, 8403, 6745, 8319, 26961, 6295, 14905, 10349, 6523, 12307, 14685, 25085, 27241, 8235, 14673, 47315, 22739, 4269, 14449, 10739, 6761, 12539, 23201, 4619, 18725, 20487, 6533, 10913, 10577, 16395, 6457]

private theorem verified21 : checkFrom 673 row21 = true := by decide +kernel

private def row22 : List ℕ := [8853, 6301, 12779, 22961, 30991, 6223, 35249, 26881, 6461, 10697, 4275, 6701, 10871, 18955, 16575, 23129, 4637, 10731, 4277, 10269, 37363, 14499, 8601, 10473, 4643, 14485, 30733, 26637, 6307, 6715, 16763, 6553]

private theorem verified22 : checkFrom 705 row22 = true := by decide +kernel

private def row23 : List ℕ := [8883, 14577, 12637, 38953, 8331, 10893, 21171, 14913, 22959, 6227, 8799, 10629, 18469, 14535, 6311, 14689, 10481, 6563, 16443, 47477, 6817, 6481, 14367, 0, 4667, 10301, 4287, 14757, 0, 18763, 12565, 22985]

private theorem verified23 : checkFrom 737 row23 = true := by decide +kernel

private def row24 : List ℕ := [4673, 6743, 4289, 15045, 18871, 10271, 16493, 43601, 10613, 6317, 12829, 0, 12787, 22877, 23201, 27241, 6493, 10523, 4293, 6757, 16421, 6583, 10683, 14433, 8539, 6497, 4295, 31141, 16521, 22805, 22911, 6233]

private theorem verified24 : checkFrom 769 row24 = true := by decide +kernel

private def row25 : List ℕ := [4697, 14647, 8443, 10433, 6323, 19039, 23315, 6593, 4703, 22769, 8851, 18833, 0, 6325, 14835, 10697, 4709, 14937, 41003, 14905, 16833, 14487, 8655, 6785, 4715, 31267, 10637, 22877, 10439, 18473, 16397, 10473]

private theorem verified25 : checkFrom 801 row25 = true := by decide +kernel

private def row26 : List ℕ := [22707, 10607, 14745, 51513, 8349, 18701, 6517, 0, 4727, 14989, 4307, 10949, 35085, 10883, 8245, 26905, 16583, 22809, 22739, 10649, 14719, 23015, 14685, 6905, 4739, 10343, 6335, 14845, 32805, 6623, 45393, 22985]

private theorem verified26 : checkFrom 833 row26 = true := by decide +kernel

private def row27 : List ℕ := [6913, 18571, 8463, 6337, 8355, 22679, 21081, 6241, 26655, 23337, 6533, 15069, 10661, 6827, 10451, 14785, 4757, 22805, 23141, 10629, 26823, 6341, 8691, 22961, 8581, 14445, 4319, 19313, 6541, 10991, 6343, 26905]

private theorem verified27 : checkFrom 865 row27 = true := by decide +kernel

private def row28 : List ℕ := [4769, 6643, 8473, 14685, 14667, 6545, 16511, 26961, 27363, 14373, 4323, 6245, 23129, 6953, 37103, 10313, 27067, 18511, 4325, 6653, 16427, 10901, 16743, 6553, 4787, 27055, 12929, 10277, 19003, 6247, 26997, 18833]

private theorem verified28 : checkFrom 897 row28 = true := by decide +kernel

private def row29 : List ℕ := [10463, 14355, 4329, 27181, 14793, 27453, 14565, 10577, 13199, 11103, 10841, 22629, 8839, 11069, 8251, 19073, 4805, 10959, 6565, 35249, 6355, 6883, 27243, 10697, 12791, 10469, 4335, 23405, 17027, 23391, 49793, 27033]

private theorem verified29 : checkFrom 929 row29 = true := by decide +kernel

private def row30 : List ℕ := [47213, 6251, 4337, 7001, 8373, 10781, 26727, 0, 4823, 18923, 36867, 10901, 21093, 6577, 8253, 11177, 4829, 10553, 28677, 6253, 10397, 18529, 21001, 10673, 4835, 22911, 10319, 18493, 29111, 35645, 7025, 22569]

private theorem verified30 : checkFrom 961 row30 = true := by decide +kernel

private def row31 : List ℕ := [35675, 27171, 8503, 10997, 25483, 38959, 14703, 14785, 4847, 14745, 4347, 10481, 8883, 27505, 24583, 63681, 4853, 6593, 14955, 27133, 12485, 35423, 8763, 6257, 26961, 10973, 23387, 14565, 6371, 26751, 59555, 6713]

private theorem verified31 : checkFrom 993 row31 = true := by decide +kernel

private def row32 : List ℕ := [4865, 15027, 4353, 6601, 8385, 6373, 22937, 14673, 16497, 15159, 45195, 10613, 6605, 22691, 34967, 6953, 23027, 23415, 10991, 11117, 7073, 14827, 16793, 6377, 4883, 27003, 4359, 18445, 10577, 7081, 18953, 39225]

private theorem verified32 : checkFrom 1025 row32 = true := by decide +kernel

private def row33 : List ℕ := [9183, 6967, 8523, 35865, 8391, 15333, 29133, 23337, 15075, 23409, 33289, 11009, 12971, 18683, 8259, 7097, 18485, 10283, 4365, 11273, 21417, 6743, 8799, 22769, 4907, 38915, 4367, 6385, 12499, 23255, 12439, 15313]

private theorem verified33 : checkFrom 1057 row33 = true := by decide +kernel

private def row34 : List ℕ := [9213, 14425, 21451, 60149, 11027, 11159, 22709, 18865, 4919, 10811, 7121, 14785, 8949, 26937, 10593, 22601, 4925, 19183, 4373, 15037, 32781, 22739, 37951, 10329, 8679, 6763, 12319, 23561, 11223, 14587, 16961, 18833]

private theorem verified34 : checkFrom 1089 row34 = true := by decide +kernel

private def row35 : List ℕ := [9243, 14565, 4377, 15093, 8403, 14359, 10781, 51801, 6395, 35555, 4379, 10557, 39841, 10739, 7153, 10649, 4949, 15265, 16473, 14685, 30791, 6271, 8835, 18545, 4955, 14757, 16617, 22917, 22547, 18503, 14383, 22985]

private theorem verified35 : checkFrom 1121 row35 = true := by decide +kernel

private def row36 : List ℕ := [30761, 10517, 16763, 6401, 33577, 10379, 16547, 18833, 15189, 7177, 41463, 15405, 23279, 7051, 8265, 27481, 4973, 35735, 4389, 6665, 21219, 10287, 8853, 11369, 4979, 6275, 10523, 7193, 23465, 10571, 6407, 10761]

private theorem verified36 : checkFrom 1153 row36 = true := by decide +kernel

private def row37 : List ℕ := [15255, 6803, 17367, 11333, 8415, 18623, 28751, 11289, 11099, 14799, 9163, 22785, 9015, 43861, 12721, 27753, 11393, 10817, 20877, 19309, 17043, 10433, 15075, 14977, 5003, 6413, 20589, 10337, 22929, 14559, 16403, 19633]

private theorem verified37 : checkFrom 1185 row37 = true := by decide +kernel

private def row38 : List ℕ := [6685, 11117, 6415, 18673, 8421, 15159, 18583, 59849, 5015, 15537, 4403, 14737, 12527, 22589, 10437, 6281, 14487, 7241, 15445, 15345, 14437, 14715, 41087, 22569, 28691, 11333, 4407, 14793, 45465, 6421, 14845, 14769]

private theorem verified38 : checkFrom 1217 row38 = true := by decide +kernel

private def row39 : List ℕ := [5033, 6283, 4409, 10841, 6701, 15027, 18463, 7121, 47603, 10391, 25529, 34925, 23591, 10341, 8271, 6425, 17313, 10949, 4413, 15397, 40065, 7273, 21357, 27753, 6427, 7135, 15585, 6853, 10853, 10649, 10547, 6713]

private theorem verified39 : checkFrom 1249 row39 = true := by decide +kernel

private def row40 : List ℕ := [9393, 10599, 8593, 15489, 8433, 10703, 10343, 19561, 5063, 14415, 9241, 31277, 23447, 6863, 27283, 35825, 7297, 6721, 17135, 23409, 11489, 23561, 8925, 10553, 8763, 31759, 17303, 10397, 27507, 7163, 35315, 14577]

private theorem verified40 : checkFrom 1281 row40 = true := by decide +kernel

private def row41 : List ℕ := [9423, 23147, 33369, 23757, 21099, 6437, 20757, 0, 5087, 18889, 4427, 10293, 9103, 14769, 8275, 7177, 5093, 6883, 12325, 10613, 23189, 6737, 8943, 14745, 10347, 11471, 11097, 6293, 10991, 7337, 11207, 11369]

private theorem verified41 : checkFrom 1313 row41 = true := by decide +kernel

private def row42 : List ℕ := [5105, 14803, 4433, 10941, 15217, 35825, 7345, 6745, 10673, 15165, 13229, 26961, 15333, 6295, 21309, 15585, 5117, 10349, 22911, 7205, 59603, 26721, 8961, 15369, 7361, 43999, 28679, 27241, 32827, 15009, 12479, 11561]

private theorem verified42 : checkFrom 1345 row42 = true := by decide +kernel

private def row43 : List ℕ := [5129, 19793, 6757, 64509, 6451, 30763, 15465, 6913, 5135, 10739, 4443, 6761, 28835, 36105, 22551, 26937, 21079, 11411, 4445, 11301, 32959, 10967, 6455, 35625, 5147, 10913, 10689, 10577, 7393, 15369, 23435, 6457]

private theorem verified43 : checkFrom 1377 row43 = true := by decide +kernel

private def row44 : List ℕ := [9513, 23099, 4449, 6301, 23579, 27787, 16583, 22961, 5159, 7247, 9345, 14365, 9169, 11207, 8281, 35969, 5165, 6461, 13279, 10697, 16451, 15445, 10469, 10641, 20523, 10871, 4455, 7261, 33189, 19799, 29531, 23849]

private theorem verified44 : checkFrom 1409 row44 = true := by decide +kernel

private def row45 : List ℕ := [14983, 6785, 11279, 11453, 8463, 59729, 26761, 15193, 5183, 7433, 19471, 27045, 16997, 10589, 15405, 6953, 5189, 22769, 7441, 14485, 40029, 15619, 9015, 11177, 8833, 6307, 4463, 35837, 6797, 23099, 16407, 22601]

private theorem verified45 : checkFrom 1441 row45 = true := by decide +kernel

private def row46 : List ℕ := [9573, 10299, 8653, 14577, 8469, 14517, 41999, 23849, 34857, 47471, 49721, 10893, 9213, 7465, 6805, 14913, 5213, 22959, 4469, 6973, 24773, 14397, 35085, 15313, 5219, 18469, 22751, 28053, 15255, 6311, 34089, 26713]

private theorem verified46 : checkFrom 1473 row46 = true := by decide +kernel

private def row47 : List ℕ := [5225, 10481, 21339, 10421, 8475, 6983, 29759, 48233, 13759, 6817, 4475, 6481, 68183, 11333, 12499, 15825, 17501, 22767, 6821, 10301, 27003, 7331, 9051, 39585, 10607, 15585, 4479, 19529, 26751, 19663, 23619, 22985]

private theorem verified47 : checkFrom 1505 row47 = true := by decide +kernel

private def row48 : List ℕ := [5249, 18451, 15027, 35205, 11103, 26697, 43015, 7345, 15345, 7003, 12331, 15189, 25727, 18853, 8289, 39961, 19429, 10613, 4485, 6317, 16457, 31087, 9069, 59993, 5267, 15643, 26661, 15517, 16653, 11117, 18935, 11369]

private theorem verified48 : checkFrom 1537 row48 = true := by decide +kernel

private def row49 : List ℕ := [9663, 6493, 8683, 11309, 16851, 14593, 17393, 14529, 6845, 22841, 9475, 7373, 9279, 10683, 21319, 14433, 7553, 10811, 4493, 6497, 30833, 27753, 27283, 31937, 22607, 31223, 6853, 11453, 19891, 19813, 46209, 24009]

private theorem verified49 : checkFrom 1569 row49 = true := by decide +kernel

private def row50 : List ℕ := [5297, 11009, 4497, 27165, 17663, 10497, 28713, 10433, 23645, 6323, 27501, 7577, 9301, 11273, 6503, 19649, 5309, 35639, 27103, 22769, 14733, 11343, 20691, 18833, 14535, 27615, 37793, 6325, 23255, 14835, 18875, 10697]

private theorem verified50 : checkFrom 1601 row50 = true := by decide +kernel

private def row51 : List ℕ := [9723, 10959, 4505, 14937, 8499, 23435, 11289, 14905, 5327, 18655, 33981, 11621, 13339, 15243, 8295, 11097, 5333, 15885, 6511, 19309, 26937, 7063, 23759, 51873, 36387, 10439, 16721, 18473, 30971, 39621, 39603, 24137]

private theorem verified51 : checkFrom 1633 row51 = true := by decide +kernel

private def row52 : List ℕ := [5345, 7625, 8713, 11441, 8505, 14745, 21633, 7073, 13171, 10307, 4515, 11849, 9345, 6517, 19883, 64689, 10509, 14439, 4517, 14989, 13739, 10847, 17043, 11793, 8931, 19663, 11187, 11729, 29769, 11663, 35555, 11529]

private theorem verified52 : checkFrom 1665 row52 = true := by decide +kernel

private def row53 : List ℕ := [15375, 11123, 20497, 15585, 27087, 15517, 6901, 10649, 5375, 7471, 18011, 35933, 18643, 14685, 8299, 6905, 23519, 11337, 0, 36437, 11751, 6335, 9159, 47673, 5387, 11411, 4527, 18581, 15885, 11897, 11069, 22985]

private theorem verified53 : checkFrom 1697 row53 = true := by decide +kernel

private def row54 : List ℕ := [5393, 6913, 4529, 26665, 12625, 22571, 12529, 6337, 5399, 19183, 6917, 16005, 18475, 15367, 8301, 44665, 16793, 11567, 7697, 23337, 41183, 6533, 26997, 15945, 31951, 10661, 4535, 10521, 55913, 10451, 14695, 40633]

private theorem verified54 : checkFrom 1729 row54 = true := by decide +kernel

private def row55 : List ℕ := [5417, 22761, 45963, 11369, 8523, 20089, 14913, 14769, 5423, 26823, 4539, 6341, 21597, 10311, 12929, 23849, 11093, 10809, 16523, 14445, 41757, 10739, 33165, 19313, 54629, 6541, 18785, 14409, 25309, 6343, 32775, 24009]

private theorem verified55 : checkFrom 1761 row55 = true := by decide +kernel

private def row56 : List ℕ := [6941, 23981, 4545, 15289, 8529, 15657, 45253, 15585, 7745, 14667, 10817, 6545, 27393, 40713, 8305, 39513, 20679, 7753, 20643, 14373, 34149, 16113, 9213, 7153, 17037, 15783, 13147, 6953, 14559, 23567, 15973, 10313]

private theorem verified56 : checkFrom 1793 row56 = true := by decide +kernel

private def row57 : List ℕ := [14485, 11993, 4553, 39945, 10679, 15195, 10533, 15009, 15159, 7163, 28383, 10901, 33421, 44225, 15537, 6553, 5477, 11861, 4557, 11789, 17393, 16069, 6965, 0, 9001, 7583, 4559, 23829, 10833, 15963, 16413, 15889]

private theorem verified57 : checkFrom 1825 row57 = true := by decide +kernel

private theorem all_cases {n : ℕ} (hn : 0 < n) (hmax : n ≤ 1848) : ¬ hasPair n ↔ n ∈ listed := by
  by_cases h29 : n < 929
  · by_cases h14 : n < 449
    · by_cases h7 : n < 225
      · by_cases h3 : n < 97
        · by_cases h1 : n < 33
          · exact chunk_sound row0 1 n verified0 (by omega) (by change n < 33; omega) hmax
          · by_cases h2 : n < 65
            · exact chunk_sound row1 33 n verified1 (by omega) (by change n < 65; omega) hmax
            · exact chunk_sound row2 65 n verified2 (by omega) (by change n < 97; omega) hmax
        · by_cases h5 : n < 161
          · by_cases h4 : n < 129
            · exact chunk_sound row3 97 n verified3 (by omega) (by change n < 129; omega) hmax
            · exact chunk_sound row4 129 n verified4 (by omega) (by change n < 161; omega) hmax
          · by_cases h6 : n < 193
            · exact chunk_sound row5 161 n verified5 (by omega) (by change n < 193; omega) hmax
            · exact chunk_sound row6 193 n verified6 (by omega) (by change n < 225; omega) hmax
      · by_cases h10 : n < 321
        · by_cases h8 : n < 257
          · exact chunk_sound row7 225 n verified7 (by omega) (by change n < 257; omega) hmax
          · by_cases h9 : n < 289
            · exact chunk_sound row8 257 n verified8 (by omega) (by change n < 289; omega) hmax
            · exact chunk_sound row9 289 n verified9 (by omega) (by change n < 321; omega) hmax
        · by_cases h12 : n < 385
          · by_cases h11 : n < 353
            · exact chunk_sound row10 321 n verified10 (by omega) (by change n < 353; omega) hmax
            · exact chunk_sound row11 353 n verified11 (by omega) (by change n < 385; omega) hmax
          · by_cases h13 : n < 417
            · exact chunk_sound row12 385 n verified12 (by omega) (by change n < 417; omega) hmax
            · exact chunk_sound row13 417 n verified13 (by omega) (by change n < 449; omega) hmax
    · by_cases h21 : n < 673
      · by_cases h17 : n < 545
        · by_cases h15 : n < 481
          · exact chunk_sound row14 449 n verified14 (by omega) (by change n < 481; omega) hmax
          · by_cases h16 : n < 513
            · exact chunk_sound row15 481 n verified15 (by omega) (by change n < 513; omega) hmax
            · exact chunk_sound row16 513 n verified16 (by omega) (by change n < 545; omega) hmax
        · by_cases h19 : n < 609
          · by_cases h18 : n < 577
            · exact chunk_sound row17 545 n verified17 (by omega) (by change n < 577; omega) hmax
            · exact chunk_sound row18 577 n verified18 (by omega) (by change n < 609; omega) hmax
          · by_cases h20 : n < 641
            · exact chunk_sound row19 609 n verified19 (by omega) (by change n < 641; omega) hmax
            · exact chunk_sound row20 641 n verified20 (by omega) (by change n < 673; omega) hmax
      · by_cases h25 : n < 801
        · by_cases h23 : n < 737
          · by_cases h22 : n < 705
            · exact chunk_sound row21 673 n verified21 (by omega) (by change n < 705; omega) hmax
            · exact chunk_sound row22 705 n verified22 (by omega) (by change n < 737; omega) hmax
          · by_cases h24 : n < 769
            · exact chunk_sound row23 737 n verified23 (by omega) (by change n < 769; omega) hmax
            · exact chunk_sound row24 769 n verified24 (by omega) (by change n < 801; omega) hmax
        · by_cases h27 : n < 865
          · by_cases h26 : n < 833
            · exact chunk_sound row25 801 n verified25 (by omega) (by change n < 833; omega) hmax
            · exact chunk_sound row26 833 n verified26 (by omega) (by change n < 865; omega) hmax
          · by_cases h28 : n < 897
            · exact chunk_sound row27 865 n verified27 (by omega) (by change n < 897; omega) hmax
            · exact chunk_sound row28 897 n verified28 (by omega) (by change n < 929; omega) hmax
  · by_cases h43 : n < 1377
    · by_cases h36 : n < 1153
      · by_cases h32 : n < 1025
        · by_cases h30 : n < 961
          · exact chunk_sound row29 929 n verified29 (by omega) (by change n < 961; omega) hmax
          · by_cases h31 : n < 993
            · exact chunk_sound row30 961 n verified30 (by omega) (by change n < 993; omega) hmax
            · exact chunk_sound row31 993 n verified31 (by omega) (by change n < 1025; omega) hmax
        · by_cases h34 : n < 1089
          · by_cases h33 : n < 1057
            · exact chunk_sound row32 1025 n verified32 (by omega) (by change n < 1057; omega) hmax
            · exact chunk_sound row33 1057 n verified33 (by omega) (by change n < 1089; omega) hmax
          · by_cases h35 : n < 1121
            · exact chunk_sound row34 1089 n verified34 (by omega) (by change n < 1121; omega) hmax
            · exact chunk_sound row35 1121 n verified35 (by omega) (by change n < 1153; omega) hmax
      · by_cases h39 : n < 1249
        · by_cases h37 : n < 1185
          · exact chunk_sound row36 1153 n verified36 (by omega) (by change n < 1185; omega) hmax
          · by_cases h38 : n < 1217
            · exact chunk_sound row37 1185 n verified37 (by omega) (by change n < 1217; omega) hmax
            · exact chunk_sound row38 1217 n verified38 (by omega) (by change n < 1249; omega) hmax
        · by_cases h41 : n < 1313
          · by_cases h40 : n < 1281
            · exact chunk_sound row39 1249 n verified39 (by omega) (by change n < 1281; omega) hmax
            · exact chunk_sound row40 1281 n verified40 (by omega) (by change n < 1313; omega) hmax
          · by_cases h42 : n < 1345
            · exact chunk_sound row41 1313 n verified41 (by omega) (by change n < 1345; omega) hmax
            · exact chunk_sound row42 1345 n verified42 (by omega) (by change n < 1377; omega) hmax
    · by_cases h50 : n < 1601
      · by_cases h46 : n < 1473
        · by_cases h44 : n < 1409
          · exact chunk_sound row43 1377 n verified43 (by omega) (by change n < 1409; omega) hmax
          · by_cases h45 : n < 1441
            · exact chunk_sound row44 1409 n verified44 (by omega) (by change n < 1441; omega) hmax
            · exact chunk_sound row45 1441 n verified45 (by omega) (by change n < 1473; omega) hmax
        · by_cases h48 : n < 1537
          · by_cases h47 : n < 1505
            · exact chunk_sound row46 1473 n verified46 (by omega) (by change n < 1505; omega) hmax
            · exact chunk_sound row47 1505 n verified47 (by omega) (by change n < 1537; omega) hmax
          · by_cases h49 : n < 1569
            · exact chunk_sound row48 1537 n verified48 (by omega) (by change n < 1569; omega) hmax
            · exact chunk_sound row49 1569 n verified49 (by omega) (by change n < 1601; omega) hmax
      · by_cases h54 : n < 1729
        · by_cases h52 : n < 1665
          · by_cases h51 : n < 1633
            · exact chunk_sound row50 1601 n verified50 (by omega) (by change n < 1633; omega) hmax
            · exact chunk_sound row51 1633 n verified51 (by omega) (by change n < 1665; omega) hmax
          · by_cases h53 : n < 1697
            · exact chunk_sound row52 1665 n verified52 (by omega) (by change n < 1697; omega) hmax
            · exact chunk_sound row53 1697 n verified53 (by omega) (by change n < 1729; omega) hmax
        · by_cases h56 : n < 1793
          · by_cases h55 : n < 1761
            · exact chunk_sound row54 1729 n verified54 (by omega) (by change n < 1761; omega) hmax
            · exact chunk_sound row55 1761 n verified55 (by omega) (by change n < 1793; omega) hmax
          · by_cases h57 : n < 1825
            · exact chunk_sound row56 1793 n verified56 (by omega) (by change n < 1825; omega) hmax
            · exact chunk_sound row57 1825 n verified57 (by omega) (by change n < 1857; omega) hmax

end A242441Certificate

theorem OMA.solution : OMA.R_oeis_a242441_R1.H1 := by
  intro n hn hmax
  simpa only [A242441Certificate.hasPair, A242441Certificate.listed, List.mem_cons,
    List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    using A242441Certificate.all_cases hn hmax

end
end
