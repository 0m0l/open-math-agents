-- Credit: @GusEllerm
import OMAStatements.S_mo_322405

private lemma zmod_isUnit_or_dvd {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (x : ZMod (p ^ n)) :
    IsUnit x ∨ p ∣ x.val := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  by_cases hd : p ∣ x.val
  · exact Or.inr hd
  · left
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    have hcop : Nat.Coprime x.val p := (hp.coprime_iff_not_dvd.mpr hd).symm
    exact hcop.pow_right n

private lemma addOrderOf_one_pair {N : ℕ} [NeZero N] (a : ZMod N) :
    addOrderOf ((1 : ZMod N), a) = N := by
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul (NeZero.pos N)
  · ext <;> simp
  · intro q hq hqd h0
    have h1 : ((N / q : ℕ) : ZMod N) = 0 := by
      have := congrArg Prod.fst h0
      simpa using this
    rw [ZMod.natCast_eq_zero_iff] at h1
    have hpos : 0 < N / q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hqd) hq.pos
    have hle : N ≤ N / q := Nat.le_of_dvd hpos h1
    have hlt : N / q < N := Nat.div_lt_self (NeZero.pos N) hq.one_lt
    omega

private lemma addOrderOf_pair_one {N : ℕ} [NeZero N] (a : ZMod N) :
    addOrderOf (a, (1 : ZMod N)) = N := by
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul (NeZero.pos N)
  · ext <;> simp
  · intro q hq hqd h0
    have h1 : ((N / q : ℕ) : ZMod N) = 0 := by
      have := congrArg Prod.snd h0
      simpa using this
    rw [ZMod.natCast_eq_zero_iff] at h1
    have hpos : 0 < N / q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hqd) hq.pos
    have hle : N ≤ N / q := Nat.le_of_dvd hpos h1
    have hlt : N / q < N := Nat.div_lt_self (NeZero.pos N) hq.one_lt
    omega

private lemma zmultiples_card_eq_addOrderOf {G : Type*} [AddCommGroup G] (x : G) :
    Nat.card (AddSubgroup.zmultiples x) = addOrderOf x := by
  simp [Nat.card_zmultiples]

private lemma isAddCyclic_zmultiples {G : Type*} [AddCommGroup G] (x : G) :
    IsAddCyclic (AddSubgroup.zmultiples x) :=
  ⟨⟨⟨x, AddSubgroup.mem_zmultiples x⟩, fun ⟨y, hy⟩ => by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact ⟨k, rfl⟩⟩⟩

private lemma zmultiples_unit_scale {N : ℕ} [NeZero N] (u : (ZMod N)ˣ)
    (x : ZMod N × ZMod N) :
    AddSubgroup.zmultiples ((u : ZMod N) * x.1, (u : ZMod N) * x.2) =
      AddSubgroup.zmultiples x := by
  apply le_antisymm
  · rw [AddSubgroup.zmultiples_le]
    refine ⟨(u : ZMod N).val, ?_⟩
    ext <;> simp [zsmul_eq_mul]
  · rw [AddSubgroup.zmultiples_le]
    refine ⟨((u⁻¹ : (ZMod N)ˣ) : ZMod N).val, ?_⟩
    ext <;> simp [zsmul_eq_mul, ← mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_322405.main := by
  classical
  intro p n hp hn
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp.pos (n - 1)).ne'⟩
  let Target := {H : AddSubgroup (ZMod (p ^ n) × ZMod (p ^ n)) // IsAddCyclic H ∧ Nat.card H = p ^ n}
  let toFun : ZMod (p ^ n) ⊕ ZMod (p ^ (n - 1)) → Target := fun
    | Sum.inl a =>
        ⟨AddSubgroup.zmultiples (1, a),
          isAddCyclic_zmultiples _,
          by rw [zmultiples_card_eq_addOrderOf, addOrderOf_one_pair]⟩
    | Sum.inr b =>
        ⟨AddSubgroup.zmultiples ((p : ZMod (p ^ n)) * (b.val : ZMod (p ^ n)), 1),
          isAddCyclic_zmultiples _,
          by rw [zmultiples_card_eq_addOrderOf, addOrderOf_pair_one]⟩
  have hinj : Function.Injective toFun := by
    rintro (a1 | b1) (a2 | b2) h
    · have hmem : ((1 : ZMod (p ^ n)), a1) ∈ AddSubgroup.zmultiples ((1 : ZMod (p ^ n)), a2) := by
        have hsub : AddSubgroup.zmultiples ((1 : ZMod (p ^ n)), a1) =
            AddSubgroup.zmultiples ((1 : ZMod (p ^ n)), a2) := congrArg Subtype.val h
        rw [← hsub]
        exact AddSubgroup.mem_zmultiples _
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have h1 : (k : ZMod (p ^ n)) = 1 := by
        have := congrArg Prod.fst hk
        simpa [zsmul_eq_mul] using this
      have h2 : (k : ZMod (p ^ n)) * a2 = a1 := by
        have := congrArg Prod.snd hk
        simpa [zsmul_eq_mul] using this
      rw [h1, one_mul] at h2
      exact congrArg Sum.inl h2.symm
    · exfalso
      have hmem : ((1 : ZMod (p ^ n)), a1) ∈
          AddSubgroup.zmultiples ((p : ZMod (p ^ n)) * (b2.val : ZMod (p ^ n)), 1) := by
        have hsub : AddSubgroup.zmultiples ((1 : ZMod (p ^ n)), a1) =
            AddSubgroup.zmultiples ((p : ZMod (p ^ n)) * (b2.val : ZMod (p ^ n)), 1) :=
          congrArg Subtype.val h
        rw [← hsub]
        exact AddSubgroup.mem_zmultiples _
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have h1 : (k : ZMod (p ^ n)) * ((p : ZMod (p ^ n)) * (b2.val : ZMod (p ^ n))) = 1 := by
        have := congrArg Prod.fst hk
        simpa [zsmul_eq_mul] using this
      have hunit : IsUnit (p : ZMod (p ^ n)) :=
        isUnit_iff_exists_inv.mpr ⟨(k : ZMod (p ^ n)) * (b2.val : ZMod (p ^ n)),
          by linear_combination h1⟩
      rw [ZMod.isUnit_iff_coprime] at hunit
      have hdvd : p ∣ Nat.gcd p (p ^ n) :=
        Nat.dvd_gcd dvd_rfl (dvd_pow_self p (by omega))
      rw [Nat.Coprime] at hunit
      rw [hunit] at hdvd
      exact hp.not_dvd_one hdvd
    · exfalso
      have hmem : ((1 : ZMod (p ^ n)), a2) ∈
          AddSubgroup.zmultiples ((p : ZMod (p ^ n)) * (b1.val : ZMod (p ^ n)), 1) := by
        have hsub : AddSubgroup.zmultiples ((p : ZMod (p ^ n)) * (b1.val : ZMod (p ^ n)), 1) =
            AddSubgroup.zmultiples ((1 : ZMod (p ^ n)), a2) :=
          congrArg Subtype.val h
        rw [hsub]
        exact AddSubgroup.mem_zmultiples _
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have h1 : (k : ZMod (p ^ n)) * ((p : ZMod (p ^ n)) * (b1.val : ZMod (p ^ n))) = 1 := by
        have := congrArg Prod.fst hk
        simpa [zsmul_eq_mul] using this
      have hunit : IsUnit (p : ZMod (p ^ n)) :=
        isUnit_iff_exists_inv.mpr ⟨(k : ZMod (p ^ n)) * (b1.val : ZMod (p ^ n)),
          by linear_combination h1⟩
      rw [ZMod.isUnit_iff_coprime] at hunit
      have hdvd : p ∣ Nat.gcd p (p ^ n) :=
        Nat.dvd_gcd dvd_rfl (dvd_pow_self p (by omega))
      rw [Nat.Coprime] at hunit
      rw [hunit] at hdvd
      exact hp.not_dvd_one hdvd
    · have hmem : ((p : ZMod (p ^ n)) * (b1.val : ZMod (p ^ n)), (1 : ZMod (p ^ n))) ∈
          AddSubgroup.zmultiples ((p : ZMod (p ^ n)) * (b2.val : ZMod (p ^ n)), 1) := by
        have hsub : AddSubgroup.zmultiples ((p : ZMod (p ^ n)) * (b1.val : ZMod (p ^ n)), (1 : ZMod (p ^ n))) =
            AddSubgroup.zmultiples ((p : ZMod (p ^ n)) * (b2.val : ZMod (p ^ n)), 1) :=
          congrArg Subtype.val h
        rw [← hsub]
        exact AddSubgroup.mem_zmultiples _
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have h2 : (k : ZMod (p ^ n)) = 1 := by
        have := congrArg Prod.snd hk
        simpa [zsmul_eq_mul] using this
      have h1 : (p : ZMod (p ^ n)) * (b2.val : ZMod (p ^ n)) =
          (p : ZMod (p ^ n)) * (b1.val : ZMod (p ^ n)) := by
        have := congrArg Prod.fst hk
        rw [Prod.smul_fst, zsmul_eq_mul, h2, one_mul] at this
        exact this
      have hdiff : (((p : ℤ) * ((b2.val : ℤ) - (b1.val : ℤ)) : ℤ) : ZMod (p ^ n)) = 0 := by
        push_cast; linear_combination h1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiff
      have hpow : ((p ^ n : ℕ) : ℤ) = (p : ℤ) * (p ^ (n - 1) : ℤ) := by
        have : p ^ n = p * p ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
        exact_mod_cast this
      rw [hpow] at hdiff
      have hdiff' : (p ^ (n - 1) : ℤ) ∣ ((b2.val : ℤ) - (b1.val : ℤ)) :=
        (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hdiff
      have hz : (((b2.val : ℤ) - (b1.val : ℤ) : ℤ) : ZMod (p ^ (n - 1))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiff'
      push_cast at hz
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at hz
      exact congrArg Sum.inr hz.symm
  have hsurj : Function.Surjective toFun := by
    rintro ⟨H, ⟨⟨⟨⟨u, v⟩, huv⟩, hgen⟩⟩, hcard⟩
    have hH : H = AddSubgroup.zmultiples (u, v) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨k, hk⟩ := hgen ⟨x, hx⟩
        exact ⟨k, congrArg Subtype.val hk⟩
      · rw [AddSubgroup.zmultiples_le]; exact huv
    have hord : addOrderOf (u, v) = p ^ n := by
      rw [← zmultiples_card_eq_addOrderOf, ← hH, hcard]
    rcases zmod_isUnit_or_dvd hp hn u with ⟨uU, huU⟩ | hpu
    · refine ⟨Sum.inl ((uU⁻¹ : (ZMod (p ^ n))ˣ) * v), Subtype.ext ?_⟩
      dsimp only [toFun]
      rw [hH, ← zmultiples_unit_scale uU⁻¹ (u, v), ← huU]
      simp
    · rcases zmod_isUnit_or_dvd hp hn v with ⟨vU, hvU⟩ | hpv
      · set w : ZMod (p ^ n) := (vU⁻¹ : (ZMod (p ^ n))ˣ) * u
        have hpw : p ∣ w.val := by
          obtain ⟨q, hq⟩ := hpu
          have hu_eq : u = (p : ZMod (p ^ n)) * (q : ZMod (p ^ n)) := by
            rw [← ZMod.natCast_zmod_val u, hq]; push_cast; rfl
          have hw_eq : w = (p : ZMod (p ^ n)) * ((vU⁻¹ : (ZMod (p ^ n))ˣ) * (q : ZMod (p ^ n))) := by
            dsimp [w]; rw [hu_eq]; ring
          set c := ((vU⁻¹ : (ZMod (p ^ n))ˣ) * (q : ZMod (p ^ n))).val
          have hw_nat : w = ((p * c : ℕ) : ZMod (p ^ n)) := by
            rw [hw_eq]; push_cast; simp [c]
          rw [hw_nat, ZMod.val_natCast]
          exact (Nat.dvd_mod_iff (dvd_pow_self p (by omega))).mpr (dvd_mul_right p c)
        let b : ZMod (p ^ (n - 1)) := ((w.val / p : ℕ) : ZMod (p ^ (n - 1)))
        refine ⟨Sum.inr b, Subtype.ext ?_⟩
        dsimp only [toFun]
        have hpb : (p : ZMod (p ^ n)) * (b.val : ZMod (p ^ n)) = w := by
          set N := w.val
          have hbval : b.val = (N / p) % p ^ (n - 1) := by
            simp [b, N, ZMod.val_natCast]
          have hpow : p ^ n = p * p ^ (n - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
          have hmod : p * ((N / p) % p ^ (n - 1)) ≡ p * (N / p) [MOD p ^ n] := by
            rw [hpow]
            exact Nat.ModEq.mul_left' p (Nat.mod_modEq (N / p) (p ^ (n - 1)))
          rw [Nat.mul_div_cancel' hpw] at hmod
          rw [hbval, ← Nat.cast_mul, ← ZMod.natCast_zmod_val w]
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
        rw [hpb, hH, ← zmultiples_unit_scale vU⁻¹ (u, v), ← hvU]
        simp [w]
      · exfalso
        have hkill : p ^ (n - 1) • (u, v) = (0, 0) := by
          obtain ⟨qu, hqu⟩ := hpu
          obtain ⟨qv, hqv⟩ := hpv
          have hpow : p ^ n = p ^ (n - 1) * p := by
            conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
          ext
          · change (p ^ (n - 1) : ℕ) • u = 0
            rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val u, hqu, ← Nat.cast_mul, ← mul_assoc, ← hpow,
              Nat.cast_mul, ZMod.natCast_self, zero_mul]
          · change (p ^ (n - 1) : ℕ) • v = 0
            rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val v, hqv, ← Nat.cast_mul, ← mul_assoc, ← hpow,
              Nat.cast_mul, ZMod.natCast_self, zero_mul]
        have hdvd : addOrderOf (u, v) ∣ p ^ (n - 1) := addOrderOf_dvd_of_nsmul_eq_zero hkill
        rw [hord] at hdvd
        have hle : p ^ n ≤ p ^ (n - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
        have hlt : p ^ (n - 1) < p ^ n :=
          Nat.pow_lt_pow_right hp.one_lt (by omega)
        omega
  let e : ZMod (p ^ n) ⊕ ZMod (p ^ (n - 1)) ≃ Target := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card, ZMod.card]
