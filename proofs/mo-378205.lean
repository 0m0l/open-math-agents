import OMAStatements.S_mo_378205

private lemma fact_prime_5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def toCircle : ZMod 5 →+ UnitAddCircle where
  toFun a := ((a.val : ℝ) / 5 : ℝ)
  map_zero' := by simp
  map_add' a b := by
    have hdiv : ((a.val + b.val : ℕ) : ℝ) / 5 =
        (((a + b).val : ℕ) : ℝ) / 5 + (((a.val + b.val) / 5 : ℕ) : ℝ) := by
      have h : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5 :=
        (Nat.div_add_mod (a.val + b.val) 5).symm
      have h' : (a + b).val = (a.val + b.val) % 5 := ZMod.val_add a b
      rw [h']
      have hr : ((a.val + b.val : ℕ) : ℝ) =
          5 * (((a.val + b.val) / 5 : ℕ) : ℝ) + (((a.val + b.val) % 5 : ℕ) : ℝ) := by
        exact_mod_cast h
      linarith
    have hadd : ((a.val : ℝ) / 5 + (b.val : ℝ) / 5 : ℝ) =
        (((a + b).val : ℝ) / 5) + (((((a.val + b.val) / 5 : ℕ) : ℤ) : ℝ)) := by
      rw [Nat.cast_add, add_div] at hdiv
      rw [Int.cast_natCast]
      exact hdiv
    change (((((a + b).val : ℕ) : ℝ) / 5 : ℝ) : UnitAddCircle) =
      ((((a.val : ℕ) : ℝ) / 5 : ℝ) : UnitAddCircle) + ((((b.val : ℕ) : ℝ) / 5 : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_add, hadd]
    apply QuotientAddGroup.eq.mpr
    rw [neg_add_cancel_left]
    exact ⟨((a.val + b.val) / 5 : ℕ), by simp⟩

private lemma toCircle_one_ne_zero : toCircle 1 ≠ 0 := by
  intro h
  change ((((1 : ZMod 5).val : ℝ) / 5 : ℝ) : UnitAddCircle) = 0 at h
  have h1 : (1 : ZMod 5).val = 1 := by decide
  rw [h1] at h
  rw [QuotientAddGroup.eq_zero_iff] at h
  rcases h with ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one, Nat.cast_one] at hk
  have hk5 : ((5 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hk' : 5 * k = 1 := Int.cast_injective hk5
  omega

private def det3 (x y z : Fin 3 → ZMod 5) : ZMod 5 :=
  Matrix.det (Matrix.of ![x, y, z])

private lemma det3_add_left (w x y z : Fin 3 → ZMod 5) :
    det3 (w + x) y z = det3 w y z + det3 x y z := by
  simp [det3, Matrix.det_fin_three]
  ring

private lemma det3_add_mid (w x y z : Fin 3 → ZMod 5) :
    det3 w (x + y) z = det3 w x z + det3 w y z := by
  simp [det3, Matrix.det_fin_three]
  ring

private lemma det3_add_right (w x y z : Fin 3 → ZMod 5) :
    det3 w x (y + z) = det3 w x y + det3 w x z := by
  simp [det3, Matrix.det_fin_three]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_378205.main := by
  let _inst5 : Fact (Nat.Prime 5) := fact_prime_5
  refine ⟨Multiplicative (Fin 3 → ZMod 5), inferInstance, ?_, ?_, ?_⟩
  · exact Finite.of_equiv _ Multiplicative.ofAdd
  · rintro ⟨_, hcyc | ⟨n, hn, ⟨e⟩⟩⟩
    · rcases hcyc with ⟨a, ha⟩
      have ha_ord : orderOf a = Nat.card (Multiplicative (Fin 3 → ZMod 5)) :=
        orderOf_eq_card_of_forall_mem_zpowers ha
      have hcard : Nat.card (Multiplicative (Fin 3 → ZMod 5)) = 125 := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_pi]
        simp [ZMod.card]
      have ha5 : a ^ 5 = 1 := by
        apply Multiplicative.toAdd.injective
        ext i
        simp [toAdd_pow, nsmul_eq_mul]
        have : (5 : ZMod 5) = 0 := by decide
        simp [this]
      have hdvd : orderOf a ∣ 5 := orderOf_dvd_of_pow_eq_one ha5
      have hle : orderOf a ≤ 5 := Nat.le_of_dvd (by decide) hdvd
      omega
    · let _instN : NeZero n := ⟨hn.ne'⟩
      have hcardG : Nat.card (Multiplicative (Fin 3 → ZMod 5)) = 125 := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_pi]
        simp [ZMod.card]
      have hcardQ : Nat.card (QuaternionGroup n) = 4 * n := by
        rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
      have heq : Nat.card (Multiplicative (Fin 3 → ZMod 5)) = Nat.card (QuaternionGroup n) :=
        Nat.card_congr e.toEquiv
      omega
  · let c : Multiplicative (Fin 3 → ZMod 5) → Multiplicative (Fin 3 → ZMod 5) →
        Multiplicative (Fin 3 → ZMod 5) → UnitAddCircle :=
      fun x y z => toCircle (det3 (Multiplicative.toAdd x) (Multiplicative.toAdd y)
        (Multiplicative.toAdd z))
    refine ⟨c, ?_, ?_, ?_⟩
    · intro w x y z
      simp only [c, toAdd_mul, det3_add_left, det3_add_mid, det3_add_right, map_add]
      abel
    · rintro ⟨b, hb⟩
      let e0 : Multiplicative (Fin 3 → ZMod 5) := Multiplicative.ofAdd ![1, 0, 0]
      let e1 : Multiplicative (Fin 3 → ZMod 5) := Multiplicative.ofAdd ![0, 1, 0]
      let e2 : Multiplicative (Fin 3 → ZMod 5) := Multiplicative.ofAdd ![0, 0, 1]
      let alt6 : (Multiplicative (Fin 3 → ZMod 5) → Multiplicative (Fin 3 → ZMod 5) →
          Multiplicative (Fin 3 → ZMod 5) → UnitAddCircle) → UnitAddCircle :=
        fun f => f e0 e1 e2 - f e0 e2 e1 - f e1 e0 e2 + f e1 e2 e0 + f e2 e0 e1 - f e2 e1 e0
      have hcob : alt6 (OMA.S_mo_378205.coboundary b) = 0 := by
        have h01 : e1 * e0 = e0 * e1 := mul_comm _ _
        have h02 : e2 * e0 = e0 * e2 := mul_comm _ _
        have h12 : e2 * e1 = e1 * e2 := mul_comm _ _
        simp only [alt6, OMA.S_mo_378205.coboundary, h01, h02, h12]
        abel
      have hc_alt : alt6 c = toCircle 1 := by
        have h012 : det3 ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] = 1 := by decide
        have h021 : det3 ![1, 0, 0] ![0, 0, 1] ![0, 1, 0] = -1 := by decide
        have h102 : det3 ![0, 1, 0] ![1, 0, 0] ![0, 0, 1] = -1 := by decide
        have h120 : det3 ![0, 1, 0] ![0, 0, 1] ![1, 0, 0] = 1 := by decide
        have h201 : det3 ![0, 0, 1] ![1, 0, 0] ![0, 1, 0] = 1 := by decide
        have h210 : det3 ![0, 0, 1] ![0, 1, 0] ![1, 0, 0] = -1 := by decide
        simp only [alt6, c, e0, e1, e2, toAdd_ofAdd, h012, h021, h102, h120, h201, h210]
        rw [← map_sub, ← map_sub, ← map_add, ← map_add, ← map_sub]
        have h6 : (1 - (-1) - (-1) + 1 + 1 - (-1) : ZMod 5) = 1 := by decide
        rw [h6]
      have heq : alt6 (OMA.S_mo_378205.coboundary b) = alt6 c := by
        simp only [alt6, hb]
      rw [hcob, hc_alt] at heq
      exact toCircle_one_ne_zero heq.symm
    · intro S hS
      refine ⟨fun _ _ => 0, ?_⟩
      intro x y z
      simp only [OMA.S_mo_378205.coboundary, sub_self, add_zero, c]
      let M : Submodule (ZMod 5) (Fin 3 → ZMod 5) :=
        { carrier := Multiplicative.toAdd '' (S : Set (Multiplicative (Fin 3 → ZMod 5)))
          zero_mem' := ⟨1, S.one_mem, toAdd_one⟩
          add_mem' := by
            rintro a b ⟨sa, hsa, rfl⟩ ⟨sb, hsb, rfl⟩
            exact ⟨sa * sb, S.mul_mem hsa hsb, by simp⟩
          smul_mem' := by
            rintro k v ⟨sv, hsv, rfl⟩
            refine ⟨sv ^ k.val, S.pow_mem hsv k.val, ?_⟩
            ext i
            simp [toAdd_pow, nsmul_eq_mul] }
      have hM : M ≠ ⊤ := by
        intro htop
        apply hS
        ext g
        simp only [Submodule.eq_top_iff'] at htop
        obtain ⟨s, hs, hsg⟩ := htop (Multiplicative.toAdd g)
        have hgs : g = s := Multiplicative.toAdd.injective hsg.symm
        simpa [hgs] using hs
      have hrank : Module.finrank (ZMod 5) M < 3 := by
        have hlt := Submodule.finrank_lt hM
        rwa [Module.finrank_fin_fun] at hlt
      let vx : M := ⟨Multiplicative.toAdd x.1, x.1, x.2, rfl⟩
      let vy : M := ⟨Multiplicative.toAdd y.1, y.1, y.2, rfl⟩
      let vz : M := ⟨Multiplicative.toAdd z.1, z.1, z.2, rfl⟩
      have hnot : ¬ LinearIndependent (ZMod 5) ![vx, vy, vz] := by
        intro hli
        have hle := hli.fintype_card_le_finrank
        simp only [Fintype.card_fin] at hle
        omega
      rw [Fintype.not_linearIndependent_iff] at hnot
      rcases hnot with ⟨a, ha_sum, i0, hi0⟩
      have ha_vec : Matrix.vecMul a (Matrix.of ![Multiplicative.toAdd x.1,
          Multiplicative.toAdd y.1, Multiplicative.toAdd z.1]) = 0 := by
        ext j
        have hsum0 : (∑ i : Fin 3, a i • (![vx, vy, vz] i : Fin 3 → ZMod 5)) j = 0 := by
          have := congr_arg Subtype.val ha_sum
          simpa using congr_fun this j
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, vx, vy, vz, smul_eq_mul] using hsum0
      have hdet : det3 (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1)
          (Multiplicative.toAdd z.1) = 0 := by
        rw [det3, ← Matrix.exists_vecMul_eq_zero_iff]
        refine ⟨a, ?_, ha_vec⟩
        intro ha0
        exact hi0 (congr_fun ha0 i0)
      rw [hdet, map_zero]
