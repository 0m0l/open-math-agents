import OMAStatements.S_mo_395612

namespace OMAJac

theorem pow_pred_eq_one {D : Type*} [DivisionRing D] {n : ℕ} (hn : 1 < n)
    (h : ∀ x : D, x ^ n = x) {x : D} (hx : x ≠ 0) : x ^ (n - 1) = 1 := by
  have h2 : x ^ (n - 1) * x = 1 * x := by
    rw [← pow_succ, Nat.sub_add_cancel hn.le, one_mul, h]
  exact mul_right_cancel₀ hx h2

theorem eig {D : Type*} [Ring D] (a v x : D) (M : ℕ) (hv : v ^ M = 1) (ha : a ^ M = 1) :
    v * (∑ j ∈ Finset.range M, v ^ j * x * a ^ j) * a = ∑ j ∈ Finset.range M, v ^ j * x * a ^ j := by
  have key : ∀ j : ℕ, v * (v ^ j * x * a ^ j) * a = v ^ (j + 1) * x * a ^ (j + 1) := by
    intro j; rw [pow_succ', pow_succ]; simp only [mul_assoc]
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [key]
  have h1 := Finset.sum_range_succ (fun j => v ^ j * x * a ^ j) M
  have h2 := Finset.sum_range_succ' (fun j => v ^ j * x * a ^ j) M
  simp only [hv, ha, pow_zero, one_mul, mul_one] at h1 h2
  exact add_right_cancel (h2.symm.trans h1)

theorem wl {D : Type*} [DivisionRing D] (p : ℕ) [Fact p.Prime] [CharP D p] (N : ℕ) (hN : 0 < N)
    (a b : D) (ha : a ^ N = 1) (hb : b ^ N = 1) (m : ℕ) (hba : b * a = a ^ m * b) :
    a * b = b * a := by
  classical
  letI := ZMod.algebra D p
  let G : Set D := {z | ∃ i j : ℕ, z = a ^ i * b ^ j}
  have pm : ∀ (c : D), c ^ N = 1 → ∀ i, c ^ (i % N) = c ^ i := fun c hc i => by
    conv_rhs => rw [← Nat.mod_add_div i N, pow_add, pow_mul, hc, one_pow, mul_one]
  have hGfin : G.Finite := by
    apply ((Finset.range N ×ˢ Finset.range N).image (fun ij : ℕ × ℕ => a ^ ij.1 * b ^ ij.2)).finite_toSet.subset
    rintro z ⟨i, j, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range, Prod.exists]
    exact ⟨i % N, j % N, ⟨Nat.mod_lt _ hN, Nat.mod_lt _ hN⟩, by rw [pm a ha, pm b hb]⟩
  have hc1 : ∀ i : ℕ, b * a ^ i = a ^ (i * m) * b := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hba, ← mul_assoc, ← pow_add, add_mul, one_mul]
  have hc2 : ∀ j i : ℕ, b ^ j * a ^ i = a ^ (i * m ^ j) * b ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro i
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, hc1, mul_assoc, ← pow_succ', pow_succ,
        mul_assoc, mul_comm (m ^ j) m, ← mul_assoc i]
      ring_nf
  have hGmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G := by
    rintro _ ⟨i, j, rfl⟩ _ ⟨k, l, rfl⟩
    refine ⟨i + k * m ^ j, j + l, ?_⟩
    rw [pow_add, pow_add, mul_assoc, ← mul_assoc (b ^ j), hc2, mul_assoc, ← mul_assoc (a ^ i)]
  have h1G : (1 : D) ∈ G := ⟨0, 0, by simp⟩
  let V := Submodule.span (ZMod p) G
  have hVmul : ∀ x y, x ∈ V → y ∈ V → x * y ∈ V := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx' =>
      induction hy using Submodule.span_induction with
      | mem y hy' => exact Submodule.subset_span (hGmul x hx' y hy')
      | zero => simp
      | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul r y _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h1
    | zero => simp
    | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul r x _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h1
  haveI : Module.Finite (ZMod p) V := Module.Finite.span_of_finite _ hGfin
  haveI : Finite V := Module.finite_of_finite (ZMod p)
  let S := (V.toSubalgebra (Submodule.subset_span h1G) hVmul).toSubring
  haveI : Finite S := (inferInstance : Finite V)
  have hF := Finite.isDomain_to_isField S
  have haS : a ∈ S := Submodule.subset_span ⟨1, 0, by simp⟩
  have hbS : b ∈ S := Submodule.subset_span ⟨0, 1, by simp⟩
  have := hF.mul_comm ⟨a, haS⟩ ⟨b, hbS⟩
  exact congrArg Subtype.val this

theorem divcomm {D : Type*} [DivisionRing D] {n : ℕ} (hn : 1 < n) (h : ∀ x : D, x ^ n = x)
    (a x : D) : a * x = x * a := by
  by_contra hxa
  have ha0 : a ≠ 0 := by rintro rfl; simp at hxa
  have h2 : ((2 ^ n - 2 : ℕ) : D) = 0 := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn.le
    rw [Nat.cast_sub this, Nat.cast_pow, Nat.cast_ofNat, h 2, sub_self]
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hp : (ringChar D).Prime := by
    refine (CharP.char_is_prime_or_zero D (ringChar D)).resolve_right (fun h0 => ?_)
    have := (CharP.cast_eq_zero_iff D (ringChar D) _).1 h2
    rw [h0, zero_dvd_iff] at this
    omega
  set p := ringChar D with hpdef
  haveI := Fact.mk hp
  have hfin : IsOfFinOrder a :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨n - 1, by omega, pow_pred_eq_one hn h ha0⟩
  set M := orderOf a with hMdef
  have hM0 : 0 < M := hfin.orderOf_pos
  have haM : a ^ M = 1 := pow_orderOf_eq_one a
  have hMD : (M : D) ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := (CharP.cast_eq_zero_iff D p M).1 h0
    have ht0 : t ≠ 0 := by rintro rfl; omega
    have htM : t < M := by
      have : 2 * t ≤ p * t := Nat.mul_le_mul_right t hp.two_le
      omega
    have hu : (a ^ t - 1) ^ p = 0 := by
      rw [sub_pow_char_of_commute p (Commute.one_right (a ^ t)), one_pow, ← pow_mul,
        show t * p = M by rw [ht, mul_comm], haM, sub_self]
    have := pow_eq_zero_iff hp.ne_zero |>.1 hu
    exact pow_ne_one_of_lt_orderOf ht0 htM (sub_eq_zero.1 this)
  let S : ℕ → D := fun k => ∑ j ∈ Finset.range M, (a ^ k) ^ j * x * a ^ j
  have hsum : ∑ k ∈ Finset.range M, S k = (M : D) * x := by
    simp only [S]
    rw [Finset.sum_comm, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      have : ∀ k : ℕ, (a ^ k) ^ j * x * a ^ j = (a ^ j) ^ k * x * a ^ j := by
        intro k; rw [← pow_mul, ← pow_mul, mul_comm]
      simp_rw [this, ← Finset.sum_mul]
      have hne : a ^ j ≠ 1 := by
        have hjM : j < M := Finset.mem_range.1 (by assumption)
        exact pow_ne_one_of_lt_orderOf hj0 hjM
      rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, haM, one_pow, sub_self, zero_div,
        zero_mul, zero_mul]
    · intro h0; exact absurd (Finset.mem_range.2 hM0) h0
  have heig : ∀ k, a ^ k * S k * a = S k := fun k =>
    eig a (a ^ k) x M (by rw [← pow_mul, mul_comm, pow_mul, haM, one_pow]) haM
  by_cases hall : ∀ k ∈ Finset.range M, a * S k = S k * a
  · apply hxa
    have : a * ((M : D) * x) = ((M : D) * x) * a := by
      rw [← hsum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl hall
    rw [← mul_assoc, (Nat.cast_commute M a).symm.eq, mul_assoc, mul_assoc] at this
    exact mul_left_cancel₀ hMD this
  · push_neg at hall
    obtain ⟨k, -, hne⟩ := hall
    have hb : a ^ k * S k * a = S k := heig k
    have hb0 : S k ≠ 0 := by intro h0; apply hne; rw [h0]; simp
    have hkM : a ^ (k * (M - 1)) * a ^ k = 1 := by
      rw [← pow_add, show k * (M - 1) + k = M * k by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hM0, mul_comm], pow_mul, haM,
        one_pow]
    have hrel : S k * a = a ^ (k * (M - 1)) * S k := by
      calc S k * a = (a ^ (k * (M - 1)) * a ^ k) * S k * a := by rw [hkM, one_mul]
        _ = a ^ (k * (M - 1)) * (a ^ k * S k * a) := by simp only [mul_assoc]
        _ = a ^ (k * (M - 1)) * S k := by rw [hb]
    exact hne (wl p (n - 1) (by omega) a (S k) (pow_pred_eq_one hn h ha0)
      (pow_pred_eq_one hn h hb0) _ hrel)


def IsI {R : Type*} [Ring R] (c : R) (S : Set R) : Prop :=
  (0 : R) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) ∧ (∀ r a : R, a ∈ S → r * a ∈ S) ∧
    (∀ r a : R, a ∈ S → a * r ∈ S) ∧ c ∉ S

def con {R : Type*} [Ring R] (S : Set R) (h0 : (0 : R) ∈ S) (hs : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S)
    (hl : ∀ r a : R, a ∈ S → r * a ∈ S) (hr : ∀ r a : R, a ∈ S → a * r ∈ S) : RingCon R where
  r a b := a - b ∈ S
  iseqv :=
    { refl := fun a => by simpa using h0
      symm := fun {a b} h => by
        have := hs 0 h0 _ h
        rwa [zero_sub, neg_sub] at this
      trans := fun {a b c} h1 h2 => by
        have := hs _ h1 _ (hs 0 h0 _ h2)
        rwa [zero_sub, sub_neg_eq_add, sub_add_sub_cancel] at this }
  add' := fun {a b c d} h1 h2 => by
    have := hs _ h1 _ (hs 0 h0 _ h2)
    convert this using 1
    abel
  mul' := fun {a b c d} h1 h2 => by
    have := hs _ (hr c _ h1) _ (hs 0 h0 _ (hl b _ h2))
    convert this using 1
    noncomm_ring

theorem red {Q : Type*} [Ring Q] {n : ℕ} (hn : 1 < n) (h : ∀ x : Q, x ^ n = x) (q : Q)
    (hq : q * q = 0) : q = 0 := by
  rw [← h q, show n = 2 + (n - 2) by omega, pow_add, sq, hq, zero_mul]

theorem idem_central {Q : Type*} [Ring Q] (hred : ∀ q : Q, q * q = 0 → q = 0) (e : Q)
    (he : e * e = e) (r : Q) : e * r = r * e := by
  have he' : ∀ z, e * (e * z) = e * z := fun z => by rw [← mul_assoc, he]
  have h1 : e * r - e * r * e = 0 := hred _ (by
    calc (e * r - e * r * e) * (e * r - e * r * e)
        = e * (r * (e * r)) - e * (r * (e * (r * e))) - e * (r * (e * (e * r)))
          + e * (r * (e * (e * (r * e)))) := by noncomm_ring
      _ = 0 := by simp only [he']; abel)
  have h2 : r * e - e * r * e = 0 := hred _ (by
    calc (r * e - e * r * e) * (r * e - e * r * e)
        = r * (e * (r * e)) - r * (e * (e * (r * e))) - e * (r * (e * (r * e)))
          + e * (r * (e * (e * (r * e)))) := by noncomm_ring
      _ = 0 := by simp only [he']; abel)
  rw [sub_eq_zero] at h1 h2
  rw [h1, h2]

theorem part_a {R : Type*} [Ring R] {n : ℕ} (hn : 1 < n) (h : ∀ x : R, x ^ n = x) (x y : R) :
    x * y = y * x := by
  by_contra hxy
  set c := x * y - y * x with hc
  have hc0 : c ≠ 0 := sub_ne_zero.2 hxy
  have hbase : IsI c ({0} : Set R) := by
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb
      simp only [Set.mem_singleton_iff] at ha hb ⊢
      rw [ha, hb, sub_zero]
    · intro r a ha
      simp only [Set.mem_singleton_iff] at ha ⊢
      rw [ha, mul_zero]
    · intro r a ha
      simp only [Set.mem_singleton_iff] at ha ⊢
      rw [ha, zero_mul]
    · simpa using hc0
  obtain ⟨P, -, hPmax⟩ := zorn_subset_nonempty {S | IsI c S} (by
    intro ch hch hchain hne
    refine ⟨⋃₀ ch, ⟨?_, ?_, ?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs⟩ := hne
      exact ⟨s, hs, (hch hs).1⟩
    · rintro a ⟨s, hs, has⟩ b ⟨t, ht, hbt⟩
      rcases hchain.total hs ht with hst | hts
      · exact ⟨t, ht, (hch ht).2.1 a (hst has) b hbt⟩
      · exact ⟨s, hs, (hch hs).2.1 a has b (hts hbt)⟩
    · rintro r a ⟨s, hs, has⟩
      exact ⟨s, hs, (hch hs).2.2.1 r a has⟩
    · rintro r a ⟨s, hs, has⟩
      exact ⟨s, hs, (hch hs).2.2.2.1 r a has⟩
    · rintro ⟨s, hs, hcs⟩
      exact (hch hs).2.2.2.2 hcs) {0} hbase
  obtain ⟨h0, hs, hl, hr, hcP⟩ := hPmax.prop
  let C := con P h0 hs hl hr
  let f := C.mk'
  have hf : Function.Surjective f := C.mk'_surjective
  have hker : ∀ u : R, f u = 0 ↔ u ∈ P := by
    intro u
    rw [← map_zero f]
    change (u : C.Quotient) = ((0 : R) : C.Quotient) ↔ u ∈ P
    rw [RingCon.eq]
    change u - 0 ∈ P ↔ u ∈ P
    rw [sub_zero]
  have hQ : ∀ q : C.Quotient, q ^ n = q := by
    intro q
    obtain ⟨u, rfl⟩ := hf q
    rw [← map_pow, h]
  have hred : ∀ q : C.Quotient, q * q = 0 → q = 0 := red hn hQ
  have hfc : f c ≠ 0 := fun h' => hcP ((hker c).1 h')
  have Mx : ∀ g : C.Quotient, g * g = g → g ≠ 0 → g * f c = f c := by
    intro g hg hg0
    obtain ⟨g0, rfl⟩ := hf g
    by_contra hcT
    have hT : IsI c {r | f g0 * f r = f r} := by
      refine ⟨by simp, ?_, ?_, ?_, hcT⟩
      · intro a ha b hb
        simp only [Set.mem_setOf_eq, map_sub, mul_sub] at ha hb ⊢
        rw [ha, hb]
      · intro r a ha
        simp only [Set.mem_setOf_eq, map_mul] at ha ⊢
        rw [← mul_assoc, idem_central hred _ hg, mul_assoc, ha]
      · intro r a ha
        simp only [Set.mem_setOf_eq, map_mul] at ha ⊢
        rw [← mul_assoc, ha]
    have hPT : P ⊆ {r | f g0 * f r = f r} := by
      intro r hr'
      simp only [Set.mem_setOf_eq, (hker r).2 hr', mul_zero]
    have hTP := hPmax.2 hT hPT
    have : g0 ∈ P := hTP (show f g0 * f g0 = f g0 from hg)
    exact hg0 ((hker g0).2 this)
  have hU : ∀ z : C.Quotient, IsUnit z ∨ z = 0 := by
    intro z
    by_cases hz : z = 0
    · exact Or.inr hz
    left
    have he : z ^ (n - 1) * z ^ (n - 1) = z ^ (n - 1) := by
      rw [← pow_add, show n - 1 + (n - 1) = n + (n - 2) by omega, pow_add, hQ z, ← pow_succ',
        show n - 2 + 1 = n - 1 by omega]
    have hze : z * z ^ (n - 1) = z := by
      rw [← pow_succ', Nat.sub_add_cancel hn.le, hQ]
    have he0 : z ^ (n - 1) ≠ 0 := by
      intro h'; rw [h', mul_zero] at hze; exact hz hze.symm
    have he1 : z ^ (n - 1) = 1 := by
      by_contra he1
      have hg : (1 - z ^ (n - 1)) * (1 - z ^ (n - 1)) = 1 - z ^ (n - 1) := by
        rw [sub_mul, one_mul, mul_sub, mul_one, he, sub_self, sub_zero]
      have hg0 : 1 - z ^ (n - 1) ≠ 0 := sub_ne_zero.2 (Ne.symm he1)
      have k1 := Mx _ he he0
      have k2 := Mx _ hg hg0
      rw [sub_mul, one_mul, k1, sub_self] at k2
      exact hfc k2.symm
    refine ⟨⟨z, z ^ (n - 2), ?_, ?_⟩, rfl⟩
    · rw [← pow_succ', show n - 2 + 1 = n - 1 by omega, he1]
    · rw [← pow_succ, show n - 2 + 1 = n - 1 by omega, he1]
  haveI : Nontrivial C.Quotient := ⟨⟨f c, 0, hfc⟩⟩
  letI : DivisionRing C.Quotient := DivisionRing.ofIsUnitOrEqZero hU
  have := divcomm hn hQ (f x) (f y)
  apply hfc
  rw [hc, map_sub, map_mul, map_mul, this, sub_self]

end OMAJac

theorem OMA.solution : type_of% @OMA.S_mo_395612.main := by
  intro R _ n hn h x y
  exact OMAJac.part_a hn h x y
