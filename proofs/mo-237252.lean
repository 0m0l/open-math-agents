import OMAStatements.S_mo_237252

namespace OMA.P_mo_237252

open OMA.S_mo_237252

private structure Aff where
  k : ℤ
  x : ℚ

private lemma Aff.ext {a b : Aff} (hk : a.k = b.k) (hx : a.x = b.x) : a = b := by
  cases a
  cases b
  cases hk
  cases hx
  rfl

private instance : Group Aff where
  mul a b := ⟨a.k + b.k, a.x + (2 : ℚ) ^ a.k * b.x⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.k, -((2 : ℚ) ^ (-a.k) * a.x)⟩
  mul_assoc a b c := by
    apply Aff.ext
    · exact add_assoc a.k b.k c.k
    · change (a.x + (2 : ℚ) ^ a.k * b.x) + (2 : ℚ) ^ (a.k + b.k) * c.x =
        a.x + (2 : ℚ) ^ a.k * (b.x + (2 : ℚ) ^ b.k * c.x)
      rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      ring
  one_mul a := by
    apply Aff.ext
    · exact zero_add a.k
    · change 0 + (2 : ℚ) ^ (0 : ℤ) * a.x = a.x
      simp
  mul_one a := by
    apply Aff.ext
    · exact add_zero a.k
    · change a.x + (2 : ℚ) ^ a.k * 0 = a.x
      simp
  inv_mul_cancel a := by
    apply Aff.ext
    · exact neg_add_cancel a.k
    · change -((2 : ℚ) ^ (-a.k) * a.x) + (2 : ℚ) ^ (-a.k) * a.x = 0
      ring

private lemma Aff.mul_def (a b : Aff) :
    a * b = ⟨a.k + b.k, a.x + (2 : ℚ) ^ a.k * b.x⟩ := rfl

private def mat4 (k : ℤ) (x : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![(2 : ℚ) ^ k, x, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

private lemma mat4_zero : mat4 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat4]

private lemma mat4_mul (k l : ℤ) (x y : ℚ) :
    mat4 k x * mat4 l y = mat4 (k + l) (x + (2 : ℚ) ^ k * y) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [mat4, Matrix.mul_apply, Fin.sum_univ_four, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

private def toGL4 : Aff →* GL (Fin 4) ℚ where
  toFun a :=
    ⟨mat4 a.k a.x, mat4 (-a.k) (-((2 : ℚ) ^ (-a.k) * a.x)),
      by
        rw [mat4_mul, add_neg_cancel,
          show a.x + (2 : ℚ) ^ a.k * -((2 : ℚ) ^ (-a.k) * a.x) = 0 by
            rw [mul_neg, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), add_neg_cancel,
              zpow_zero, one_mul, add_neg_cancel],
          mat4_zero],
      by
        rw [mat4_mul, neg_add_cancel,
          show -((2 : ℚ) ^ (-a.k) * a.x) + (2 : ℚ) ^ (-a.k) * a.x = 0 by ring,
          mat4_zero]⟩
  map_one' := by
    apply Units.ext
    exact mat4_zero
  map_mul' a b := by
    apply Units.ext
    exact (mat4_mul a.k b.k a.x b.x).symm

private lemma two_zpow_injective : Function.Injective (fun k : ℤ => (2 : ℚ) ^ k) := by
  have hmono : StrictMono (fun k : ℤ => (2 : ℚ) ^ k) := by
    intro a b hab
    have hpos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    have hgt : (1 : ℚ) < (2 : ℚ) ^ (b - a) := by
      have hm : b - a = ((b - a - 1).toNat + 1 : ℕ) := by omega
      rw [hm, zpow_natCast]
      exact one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (Nat.succ_ne_zero _)
    have hmul : (2 : ℚ) ^ a * 1 < (2 : ℚ) ^ a * (2 : ℚ) ^ (b - a) :=
      mul_lt_mul_of_pos_left hgt hpos
    rw [mul_one, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), add_sub_cancel] at hmul
    exact hmul
  exact hmono.injective

private lemma toGL4_injective : Function.Injective toGL4 := by
  intro a b hab
  have hm : mat4 a.k a.x = mat4 b.k b.x :=
    congrArg (fun u : GL (Fin 4) ℚ => (u : Matrix (Fin 4) (Fin 4) ℚ)) hab
  have hk : (2 : ℚ) ^ a.k = (2 : ℚ) ^ b.k := by
    have h00 := congrFun (congrFun hm 0) 0
    simpa [mat4] using h00
  have hx : a.x = b.x := by
    have h01 := congrFun (congrFun hm 0) 1
    simpa [mat4] using h01
  exact Aff.ext (two_zpow_injective hk) hx

private lemma sum_two_terms {m : ℕ} {i j : Fin m} (hij : i < j) (f : Fin m → ℚ)
    (h0 : ∀ k : Fin m, k ≠ i → k ≠ j → f k = 0) :
    ∑ k : Fin m, f k = f i + f j := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase i) f hj]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, f k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    exact h0 k hk.2.1 hk.1
  rw [hrest, add_zero]

private lemma upperUnitriangular_no_double_conj {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℚ)
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B)
    (hconj : A * B = B * B * A) : B = 1 := by
  by_contra hB1
  have hex : ∃ (d : ℕ) (i j : Fin m), i < j ∧ j.val - i.val = d ∧ B i j ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hB1
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hnone (j.val - i.val) i j hij rfl, Matrix.one_apply_ne hij.ne]
    · simpa [IsUpperUnitriangular] using hB i i le_rfl
    · simpa [hji.ne'] using hB i j hji.le
  classical
  let d := Nat.find hex
  obtain ⟨i, j, hij, hd, hBij⟩ := Nat.find_spec hex
  have hmin : ∀ u v : Fin m, u < v → v.val - u.val < d → B u v = 0 := by
    intro u v huv hlt
    by_contra hne
    exact (Nat.find_min hex hlt) ⟨u, v, huv, rfl, hne⟩
  have hB_diag : ∀ u : Fin m, B u u = 1 := fun u => by simpa using hB u u le_rfl
  have hA_diag : ∀ u : Fin m, A u u = 1 := fun u => by simpa using hA u u le_rfl
  have hB_low : ∀ u v : Fin m, v < u → B u v = 0 := fun u v hvu => by
    simpa [hvu.ne'] using hB u v hvu.le
  have hA_low : ∀ u v : Fin m, v < u → A u v = 0 := fun u v hvu => by
    simpa [hvu.ne'] using hA u v hvu.le
  have hB_sub : ∀ u v : Fin m, v.val - u.val < d → B u v = if u = v then 1 else 0 := by
    intro u v hlt
    rcases lt_trichotomy u v with huv | rfl | hvu
    · simp [huv.ne, hmin u v huv hlt]
    · simp [hB_diag u]
    · simp [hvu.ne', hB_low u v hvu]
  have hBB_sub : ∀ u v : Fin m, u ≤ v → v.val - u.val < d →
      (B * B) u v = if u = v then 1 else 0 := by
    intro u v huv hlt
    rw [Matrix.mul_apply]
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single u (fun k _ hku => ?_) (fun hu => absurd (Finset.mem_univ u) hu)]
      · rw [hB_diag u, one_mul]
      · rcases lt_or_gt_of_ne hku with hku_lt | huk_lt
        · simp [hB_low u k hku_lt]
        · simp [hB_low k u huk_lt]
    · simp only [huv_lt.ne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases lt_or_ge k u with hku | huk
      · simp [hB_low u k hku]
      · rcases lt_or_ge v k with hvk | hkv
        · simp [hB_low k v hvk]
        · have h1 : k.val - u.val < d := by omega
          have h2 : v.val - k.val < d := by omega
          rw [hB_sub u k h1, hB_sub k v h2]
          split_ifs with h1e h2e
          · subst h1e; subst h2e; exact absurd rfl huv_lt.ne
          · simp
          · simp
          · simp
  have hAB : (A * B) i j = A i j + B i j := by
    rw [Matrix.mul_apply, sum_two_terms hij]
    · rw [hA_diag i, hB_diag j, one_mul, mul_one, add_comm]
    · intro k hki hkj
      rcases lt_or_gt_of_ne hki with hki_lt | hik_lt
      · simp [hA_low i k hki_lt]
      · rcases lt_or_gt_of_ne hkj with hkj_lt | hjk_lt
        · have hlt : j.val - k.val < d := by omega
          rw [hmin k j hkj_lt hlt, mul_zero]
        · simp [hB_low k j hjk_lt]
  have hBB : (B * B) i j = 2 * B i j := by
    rw [Matrix.mul_apply, sum_two_terms hij]
    · rw [hB_diag i, hB_diag j, one_mul, mul_one, two_mul]
    · intro k hki hkj
      rcases lt_or_gt_of_ne hki with hki_lt | hik_lt
      · simp [hB_low i k hki_lt]
      · rcases lt_or_gt_of_ne hkj with hkj_lt | hjk_lt
        · have h1 : k.val - i.val < d := by omega
          rw [hmin i k hik_lt h1, zero_mul]
        · simp [hB_low k j hjk_lt]
  have hBBA : (B * B * A) i j = A i j + 2 * B i j := by
    rw [Matrix.mul_apply, sum_two_terms hij]
    · have hBBii : (B * B) i i = 1 := by simpa using hBB_sub i i le_rfl (by omega)
      rw [hBBii, one_mul, hBB, hA_diag j, mul_one]
    · intro k hki hkj
      rcases lt_or_gt_of_ne hki with hki_lt | hik_lt
      · have hlow : (B * B) i k = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun t _ => ?_
          rcases lt_or_ge t i with hti | hit
          · simp [hB_low i t hti]
          · have htk : k < t := lt_of_lt_of_le hki_lt hit
            simp [hB_low t k htk]
        rw [hlow, zero_mul]
      · rcases lt_or_gt_of_ne hkj with hkj_lt | hjk_lt
        · have h1 : k.val - i.val < d := by omega
          have h0 : (B * B) i k = 0 := by
            simpa [hik_lt.ne] using hBB_sub i k hik_lt.le h1
          rw [h0, zero_mul]
        · simp [hA_low k j hjk_lt]
  have heq := congrFun (congrFun hconj i) j
  rw [hAB, hBBA] at heq
  have hzero : B i j = 0 := by linarith
  exact hBij hzero

private lemma mat4_zero_unip (x : ℚ) : IsUpperUnitriangular (mat4 0 x) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [mat4]

private def emb2 : Multiplicative ℤ →* GL (Fin 2) ℚ where
  toFun z :=
    ⟨!![1, ((Multiplicative.toAdd z : ℤ) : ℚ); 0, 1],
      !![1, -((Multiplicative.toAdd z : ℤ) : ℚ); 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toAdd_mul, add_comm]

private lemma emb2_injective : Function.Injective emb2 := by
  intro z w hzw
  have hm := congrArg (fun u : GL (Fin 2) ℚ => ((u : Matrix (Fin 2) (Fin 2) ℚ) 0 1)) hzw
  simpa [emb2] using hm

private lemma emb2_unip (z : Multiplicative ℤ) :
    IsUpperUnitriangular ((emb2 z : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · simp [emb2]
  · exact absurd hij (by decide)
  · simp [emb2]
  · simp [emb2]

/-- Refutes the asker's conjecture at `R = ℚ`, `n = 4` using the discrete affine group
`Aff = ℤ ⋉ ℚ` inside `GL (Fin 4) ℚ`. -/
theorem disproof_main : ¬ (type_of% @OMA.S_mo_237252.main) := by
  intro hmain
  let G : Subgroup (GL (Fin 4) ℚ) := toGL4.range
  let eG : Aff ≃* G := MonoidHom.ofInjective toGL4_injective
  let piK : Aff →* Multiplicative ℤ :=
    { toFun := fun a => Multiplicative.ofAdd a.k
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let proj : G →* Multiplicative ℤ := piK.comp eG.symm.toMonoidHom
  let N : Subgroup G := proj.ker
  have hN_unip : IsUnip ℚ N := by
    refine ⟨4, G.subtype.comp N.subtype, Subtype.coe_injective.comp Subtype.coe_injective, ?_⟩
    rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := g.2
    have hproj : proj g = 1 := hg
    have ha_eq : eG a = g := Subtype.ext ha
    have hk0 : a.k = 0 := by
      have h1 : proj (eG a) = 1 := by rw [ha_eq]; exact hproj
      simpa [proj, piK] using h1
    have hm : ((G.subtype.comp N.subtype ⟨g, hg⟩ : GL (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ) =
        mat4 0 a.x := by
      change (g.1 : Matrix (Fin 4) (Fin 4) ℚ) = mat4 0 a.x
      rw [← ha, ← hk0]
      rfl
    rw [hm]
    exact mat4_zero_unip a.x
  have hGN_unip : IsUnip ℚ (G ⧸ N) := by
    have hsurj : Function.Surjective proj := by
      intro z
      refine ⟨eG ⟨Multiplicative.toAdd z, 0⟩, ?_⟩
      simp [proj, piK]
    let qEquiv : (G ⧸ N) ≃* Multiplicative ℤ :=
      QuotientGroup.quotientKerEquivOfSurjective proj hsurj
    refine ⟨2, emb2.comp qEquiv.toMonoidHom, emb2_injective.comp qEquiv.injective, fun q => ?_⟩
    exact emb2_unip (qEquiv q)
  have hG_unip := hmain ℚ 4 (by norm_num) G N hN_unip hGN_unip
  obtain ⟨m, f, hf_inj, hf_unip⟩ := hG_unip
  let a : G := eG ⟨1, 0⟩
  let b : G := eG ⟨0, 1⟩
  have hrel_aff : (⟨1, 0⟩ : Aff) * ⟨0, 1⟩ = ⟨0, 1⟩ * ⟨0, 1⟩ * ⟨1, 0⟩ := by
    apply Aff.ext
    · simp [Aff.mul_def]
    · simp [Aff.mul_def]
      norm_num
  have hrel : a * b = b * b * a := by
    change eG ⟨1, 0⟩ * eG ⟨0, 1⟩ = eG ⟨0, 1⟩ * eG ⟨0, 1⟩ * eG ⟨1, 0⟩
    rw [← map_mul, ← map_mul, ← map_mul, hrel_aff]
  have hb_ne : b ≠ 1 := by
    intro hb1
    have h1 : (⟨0, 1⟩ : Aff) = 1 := eG.injective (by simpa [b] using hb1)
    have hx := congrArg Aff.x h1
    change (1 : ℚ) = 0 at hx
    norm_num at hx
  have hf_conj : (f a : Matrix (Fin m) (Fin m) ℚ) * (f b : Matrix (Fin m) (Fin m) ℚ) =
      (f b : Matrix (Fin m) (Fin m) ℚ) * (f b : Matrix (Fin m) (Fin m) ℚ) *
        (f a : Matrix (Fin m) (Fin m) ℚ) := by
    have h := congrArg (fun u : GL (Fin m) ℚ => (u : Matrix (Fin m) (Fin m) ℚ))
      (congrArg f hrel)
    simpa [map_mul] using h
  have hf_b1 : (f b : Matrix (Fin m) (Fin m) ℚ) = 1 :=
    upperUnitriangular_no_double_conj _ _ (hf_unip a) (hf_unip b) hf_conj
  have hfb_unit : f b = 1 := Units.ext hf_b1
  exact hb_ne (hf_inj (hfb_unit.trans (map_one f).symm))

end OMA.P_mo_237252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237252.main) :=
  OMA.P_mo_237252.disproof_main
