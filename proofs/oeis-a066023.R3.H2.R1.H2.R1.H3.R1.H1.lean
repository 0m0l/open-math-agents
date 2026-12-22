import OMAReductions.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1

namespace OMA.SecondCarryWindow

private def poly (k a b c x : ℤ) : ℤ := ((k*x-a)*x-b)*x-c

private def cubic (k s : ℤ) : ℤ → ℤ :=
  poly k (6*s^2+2) (4*s^3+9*s+2*k) (s^4+(4*s+k)^2)

private def center (k s : ℤ) : ℤ := 648*s^2+72*k*s+216-5*k^2

private def scaled (k s : ℤ) : ℤ → ℤ :=
  poly 1 (108*(6*s^2+2)) (11664*k*(4*s^3+9*s+2*k)) (1259712*k^2*(s^4+(4*s+k)^2))

private def gap (k : ℤ) : ℤ :=
  if k = 2 then 20 else if k = 3 then 45 else if k = 4 then 8 else
    if k = 5 then 17 else if k = 6 then 180 else 29

-- The sign at a positive integer locates it on the corresponding side of the positive root.
private lemma sign_at {k a b c x y : ℤ} (hk : 0 < k) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 < x) (hy : 0 < y) (hroot : poly k a b c x = 0) :
    (poly k a b c y < 0 → y < x) ∧ (0 < poly k a b c y → x < y) := by
  have he : x^2 * poly k a b c y = (y-x)*(k*x^2*y^2+b*x*y+c*(x+y)) := by
    unfold poly at hroot ⊢
    linear_combination y^2*hroot
  have hp : 0 < k*x^2*y^2+b*x*y+c*(x+y) := by positivity
  have hx2 : 0 < x^2 := by positivity
  constructor
  · intro hn
    by_contra! h
    have hb := mul_nonneg (sub_nonneg.mpr h) hp.le
    have hn' := mul_neg_of_pos_of_neg hx2 hn
    linarith only [he, hb, hn']
  · intro hn
    by_contra! h
    have hb := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le
    have hn' := mul_pos hx2 hn
    linarith only [he, hb, hn']

private lemma scaled_signs {k s : ℤ} (hk0 : 2 ≤ k) (hk1 : k ≤ 7) (hs : 128 ≤ s) :
    0 < center k s ∧ scaled k s (center k s) < 0 ∧
      0 < scaled k s (center k s+gap k) := by
  obtain ⟨t,ht,rfl⟩ : ∃ t : ℤ, 0 ≤ t ∧ s = 128+t := ⟨s-128, by omega, by ring⟩
  interval_cases k <;> refine ⟨?_,?_,?_⟩
  all_goals try apply neg_pos.mp
  all_goals
    simp only [center, scaled, poly, gap, Int.reduceEq, if_true, if_false]
    ring_nf
    positivity

-- The residue of the center modulo 108*k only depends on the deficit modulo 3*k.
private lemma center_residue {k s : ℤ} (hk0 : 2 ≤ k) (hk1 : k ≤ 7) :
    center k s % (108*k) ≤ 108*k-gap k := by
  have hk : 0 < 3*k := by omega
  let r := s % (3*k)
  let q := s / (3*k)
  have he : s = r+3*k*q := (Int.emod_add_mul_ediv s (3*k)).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hk)
  have hr1 : r < 3*k := Int.emod_lt_of_pos _ hk
  have ht : ∀ i : Fin 8, 2 ≤ i.val → ∀ j : Fin 21,
      center (i.val : ℤ) (j.val : ℤ) % (108*(i.val : ℤ)) ≤ 108*(i.val : ℤ)-gap (i.val : ℤ) := by
    decide +kernel
  let i : Fin 8 := ⟨k.toNat,by omega⟩
  let j : Fin 21 := ⟨r.toNat,by omega⟩
  have hi : (i.val : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hj : (j.val : ℤ) = r := Int.toNat_of_nonneg hr0
  have hir : 2 ≤ i.val := by change 2 ≤ k.toNat; omega
  have bound := ht i hir j
  rw [hi,hj] at bound
  calc
    center k s % (108*k) = center k r % (108*k) := by
      have heq : center k s = center k r + (108*k)*(36*r*q+54*k*q^2+2*k*q) := by
        rw [he]
        unfold center
        ring
      rw [heq, Int.add_mul_emod_self_left]
    _ ≤ _ := bound

private def lower (k s : ℤ) : ℤ := center k s / (108*k)

private def Bracket (k s : ℤ) : Prop :=
  let b := lower k s
  0 < b ∧ cubic k s b < 0 ∧ cubic k s (b+1) ≠ 0 ∧
    cubic k s (b+2) ≠ 0 ∧ 0 < cubic k s (b+3)

private instance (k s : ℤ) : Decidable (Bracket k s) := by
  unfold Bracket
  infer_instance

private lemma bracket_small {k s : ℤ} (hk0 : 2 ≤ k) (hk1 : k ≤ 7) (hs : 0 < s)
    (hbound : s < 128) : Bracket k s := by
  have ht : ∀ i : Fin 8, 2 ≤ i.val → ∀ j : Fin 128, 0 < j.val →
      Bracket (i.val : ℤ) (j.val : ℤ) := by
    decide +kernel
  let i : Fin 8 := ⟨k.toNat, by omega⟩
  let j : Fin 128 := ⟨s.toNat, by omega⟩
  have hi : (i.val : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hj : (j.val : ℤ) = s := Int.toNat_of_nonneg hs.le
  have hb := ht i (by change 2 ≤ k.toNat; omega) j (by change 0 < s.toNat; omega)
  rwa [hi,hj] at hb

private lemma no_positive_root {k s x : ℤ} (hk0 : 2 ≤ k) (hk1 : k ≤ 7) (hs : 0 < s)
    (hx : 0 < x) (hroot : cubic k s x = 0) : False := by
  have hk : 0 < k := by omega
  by_cases hsmall : s < 128
  · obtain ⟨hb,hneg,hmid₁,hmid₂,hpos⟩ := bracket_small hk0 hk1 hs hsmall
    let b := lower k s
    have hsign {y : ℤ} (hy : 0 < y) : (cubic k s y < 0 → y < x) ∧ (0 < cubic k s y → x < y) :=
      sign_at hk (by positivity : 0 ≤ 4*s^3+9*s+2*k) (by positivity : 0 ≤ s^4+(4*s+k)^2)
        hx hy hroot
    have hlo : b < x := (hsign hb).1 hneg
    have hhi : x < b+3 := (hsign (by omega : 0 < b+3)).2 hpos
    rcases (show x = b+1 ∨ x = b+2 by omega) with he | he
    · exact hmid₁ (he ▸ hroot)
    · exact hmid₂ (he ▸ hroot)
  · let X := 108*k*x
    have hX : 0 < X := by dsimp [X]; positivity
    have hscale : scaled k s X = 0 := by
      dsimp [scaled, X, poly]
      unfold cubic poly at hroot
      linear_combination (1259712*k^2)*hroot
    obtain ⟨hC,hClo,hChi⟩ := scaled_signs hk0 hk1 (by omega : 128 ≤ s)
    have hgap : 0 ≤ gap k := by unfold gap; split_ifs <;> norm_num
    have hsign {y : ℤ} (hy : 0 < y) : (scaled k s y < 0 → y < X) ∧ (0 < scaled k s y → X < y) :=
      sign_at (by norm_num : (0 : ℤ) < 1)
        (by positivity : 0 ≤ 11664*k*(4*s^3+9*s+2*k))
        (by positivity : 0 ≤ 1259712*k^2*(s^4+(4*s+k)^2)) hX hy hscale
    have hall₁ : center k s < X := (hsign hC).1 hClo
    have hall₂ : X < center k s+gap k := (hsign (add_pos_of_pos_of_nonneg hC hgap)).2 hChi
    let M := 108*k
    let a := center k s / M
    have hM : 0 < M := by dsimp [M]; positivity
    have hd : center k s = center k s % M + M*a := (Int.emod_add_mul_ediv ..).symm
    have hra := center_residue (s := s) hk0 hk1
    have har : a < x := by
      by_contra! h
      have he := mul_le_mul_of_nonneg_left h hM.le
      have hr : 0 ≤ center k s % M := Int.emod_nonneg _ hM.ne'
      change M*x ≤ M*a at he
      change center k s < M*x at hall₁
      linarith only [hd, he, hr, hall₁]
    have hle : M*(a+1) ≤ M*x := mul_le_mul_of_nonneg_left (by omega) hM.le
    change center k s % M ≤ M-gap k at hra
    change M*x < center k s+gap k at hall₂
    linarith only [hd, hra, hle, hall₂]

end OMA.SecondCarryWindow

theorem OMA.solution : OMA.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro n m p e h A L s k hChart _ _ _ _ hCarry hkle _
  rcases hChart with ⟨_, _, _, _, _, _, _, _, _, hL, hLA, _, _, _, _, _, _, _, _⟩
  rcases hCarry with ⟨hDef, _, hklo, _, _, hCub, _, _, _, _, _, _⟩
  have hs : 0 < s := by
    rw [hDef]
    exact sub_pos.mpr (by exact_mod_cast hLA)
  have hL' : 0 < (L : ℤ) := by exact_mod_cast hL
  have hroot : OMA.SecondCarryWindow.cubic k s L = 0 := by
    unfold OMA.SecondCarryWindow.cubic OMA.SecondCarryWindow.poly
    linear_combination hCub
  exact OMA.SecondCarryWindow.no_positive_root hklo hkle hs hL' hroot
