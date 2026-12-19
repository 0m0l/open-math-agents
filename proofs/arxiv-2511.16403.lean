import OMAStatements.S_arxiv_2511_16403

open OMA.S_arxiv_2511_16403

private def zeroSum (p q : ℕ) [NeZero p] : AddSubgroup (ZMod p → ZMod q) where
  carrier := {f | ∑ i, f i = 0}
  zero_mem' := by
    change (∑ _ : ZMod p, (0 : ZMod q)) = 0
    simp
  add_mem' := by
    intro a b ha hb
    change (∑ i, (a i + b i)) = 0
    change (∑ i, a i) = 0 at ha
    change (∑ i, b i) = 0 at hb
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    change (∑ i, -a i) = 0
    change (∑ i, a i) = 0 at ha
    simp [Finset.sum_neg_distrib, ha]

private abbrev QAux (p q : ℕ) [NeZero p] := Multiplicative (zeroSum p q)

private def shiftAdd (p q : ℕ) [NeZero p] (a : ZMod p) :
    zeroSum p q ≃+ zeroSum p q where
  toFun x :=
    ⟨fun i => x.1 (i + a), by
      calc
        (∑ i, x.1 (i + a)) = ∑ i, x.1 i := by
          simpa using Equiv.sum_comp (Equiv.addRight a) x.1
        _ = 0 := x.2⟩
  invFun x :=
    ⟨fun i => x.1 (i + -a), by
      calc
        (∑ i, x.1 (i + -a)) = ∑ i, x.1 i := by
          simpa using Equiv.sum_comp (Equiv.addRight (-a)) x.1
        _ = 0 := x.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp [add_assoc]
  right_inv x := by
    apply Subtype.ext
    funext i
    simp [add_assoc]
  map_add' x y := by
    rfl

private def shiftAut (p q : ℕ) [NeZero p] (a : ZMod p) : MulAut (QAux p q) :=
  (shiftAdd p q a).toMultiplicative

private def frobeniusAction (p q : ℕ) [NeZero p] :
    Multiplicative (ZMod p) →* MulAut (QAux p q) where
  toFun c := shiftAut p q (Multiplicative.toAdd c)
  map_one' := by
    ext x i
    simp [shiftAut, shiftAdd]
  map_mul' c d := by
    ext x i
    simp [shiftAut, shiftAdd, add_assoc, add_comm, add_left_comm]

private lemma mem_inr_range {N A : Type*} [Group N] [Group A]
    (φ : A →* MulAut N) (x : N ⋊[φ] A) :
    x ∈ (SemidirectProduct.inr : A →* N ⋊[φ] A).range ↔ x.left = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro hx
    refine ⟨x.right, ?_⟩
    apply SemidirectProduct.ext
    · exact hx.symm
    · rfl

private lemma frobenius_complement {N A : Type*} [Group N] [Group A]
    [Nontrivial N] [Nontrivial A] (φ : A →* MulAut N)
    (hfix : ∀ c : A, c ≠ 1 → ∀ n : N, φ c n = n → n = 1) :
    IsFrobeniusComplement
      (SemidirectProduct.inr : A →* N ⋊[φ] A).range := by
  refine ⟨?_, ?_, ?_⟩
  · intro hbot
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    have haH : (SemidirectProduct.inr : A →* N ⋊[φ] A) a ∈
        (SemidirectProduct.inr : A →* N ⋊[φ] A).range := ⟨a, rfl⟩
    rw [hbot] at haH
    have heq : (SemidirectProduct.inr : A →* N ⋊[φ] A) a = 1 :=
      Subgroup.mem_bot.mp haH
    apply ha
    exact congrArg (fun x : N ⋊[φ] A => x.right) heq
  · intro htop
    obtain ⟨n, hn⟩ := exists_ne (1 : N)
    have hin : (SemidirectProduct.inl : N →* N ⋊[φ] A) n ∈
        (SemidirectProduct.inr : A →* N ⋊[φ] A).range := by
      rw [htop]
      trivial
    have hl := (mem_inr_range φ _).mp hin
    apply hn
    exact hl
  · intro g hg h hh hgh
    have hgl : g.left ≠ 1 := by
      intro hl
      exact hg ((mem_inr_range φ g).mpr hl)
    have hhl : h.left = 1 := (mem_inr_range φ h).mp hh
    have hcl : (g * h * g⁻¹).left = 1 := (mem_inr_range φ _).mp hgh
    have hformula :
        g.left * φ (g.right * h.right * g.right⁻¹) g.left⁻¹ = 1 := by
      simpa [hhl, map_mul] using hcl
    by_cases hh1 : h = 1
    · exact hh1
    have hhr : h.right ≠ 1 := by
      intro hr
      apply hh1
      exact SemidirectProduct.ext hhl hr
    have hc : g.right * h.right * g.right⁻¹ ≠ 1 := by
      intro hc
      apply hhr
      have hc' := congrArg (fun a : A => g.right⁻¹ * a * g.right) hc
      simpa [mul_assoc] using hc'
    have hfixed : φ (g.right * h.right * g.right⁻¹) g.left⁻¹ = g.left⁻¹ := by
      apply mul_left_cancel (a := g.left)
      simpa using hformula
    have hg1 : g.left = 1 := by
      have hi := hfix _ hc g.left⁻¹ hfixed
      simpa using hi
    exact (hgl hg1).elim

private lemma action_fixed (p q : ℕ) [NeZero p]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c : Multiplicative (ZMod p)) (hc : c ≠ 1)
    (n : QAux p q) (hn : frobeniusAction p q c n = n) : n = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : Fact q.Prime := ⟨hq⟩
  let a : ZMod p := Multiplicative.toAdd c
  have ha : a ≠ 0 := by
    intro ha0
    apply hc
    apply Multiplicative.toAdd.injective
    simpa [a] using ha0
  let f : zeroSum p q := Multiplicative.toAdd n
  have hshift : ∀ i, f.1 (i + a) = f.1 i := by
    intro i
    have hi := congrArg (fun x : QAux p q => (Multiplicative.toAdd x).1 i) hn
    simpa [frobeniusAction, shiftAut, shiftAdd, f, a] using hi
  have hiter : ∀ k : ℕ, ∀ i : ZMod p, f.1 (i + k • a) = f.1 i := by
    intro k
    induction k with
    | zero =>
        intro i
        simp
    | succ k ih =>
        intro i
        rw [add_smul, one_smul, ← add_assoc, hshift]
        exact ih i
  have hconst : ∀ i, f.1 i = f.1 0 := by
    intro i
    let k := (i * a⁻¹).val
    have hk : k • a = i := by
      calc
        k • a = (k : ZMod p) * a := nsmul_eq_mul _ _
        _ = (i * a⁻¹) * a := by simp [k]
        _ = i := by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
    have hi := hiter k 0
    simpa [hk] using hi
  have hs : (∑ _i : ZMod p, f.1 0) = 0 := by
    calc
      (∑ _i : ZMod p, f.1 0) = ∑ i, f.1 i := by
        apply Finset.sum_congr rfl
        intro i _
        exact (hconst i).symm
      _ = 0 := f.2
  have hsum : p • f.1 0 = 0 := by
    simpa using hs
  have hprod : (p : ZMod q) * f.1 0 = 0 := by
    simpa [nsmul_eq_mul] using hsum
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro hzero
    have hdiv : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hzero
    rcases (Nat.dvd_prime hp).mp hdiv with hq1 | hqp
    · exact hq.ne_one hq1
    · exact hpq hqp.symm
  have hf0 : f.1 0 = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact (hp0 h).elim
    · exact h
  have hfzero : f = 0 := by
    apply Subtype.ext
    funext i
    exact (hconst i).trans hf0
  apply Multiplicative.toAdd.injective
  change f = 0
  exact hfzero

private lemma nontrivialQ (p q : ℕ) [NeZero p] [Fact p.Prime] [Fact q.Prime] :
    Nontrivial (QAux p q) := by
  classical
  let x : ZMod p → ZMod q := Pi.single 0 1 - Pi.single 1 1
  have hxsum : ∑ i, x i = 0 := by
    simp [x, Finset.sum_sub_distrib, Pi.single_apply]
  let s : zeroSum p q := ⟨x, hxsum⟩
  have hs : s ≠ 0 := by
    intro hs0
    have h := congrArg (fun t : zeroSum p q => t.1 0) hs0
    have h10 : (1 : ZMod q) = 0 := by
      simp [s, x, Pi.single_apply] at h
    exact one_ne_zero h10
  refine ⟨⟨Multiplicative.ofAdd s, 1, ?_⟩⟩
  intro h
  apply hs
  exact Multiplicative.ofAdd.injective h

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16403.main := by
  intro p q hp hq hpq
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Nontrivial (QAux p q) := nontrivialQ p q
  refine ⟨QAux p q, inferInstance, inferInstance, frobeniusAction p q, ?_, ?_⟩
  · intro x
    apply Multiplicative.toAdd.injective
    change q • Multiplicative.toAdd x = 0
    ext i
    simp [nsmul_eq_mul]
  · apply frobenius_complement
    intro c hc n hn
    exact action_fixed p q hp hq hpq c hc n hn
