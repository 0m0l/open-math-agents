import OMAStatements.S_mo_439303

open OMA.S_mo_439303

namespace OMA.P_mo_439303

structure Dat (K : Type*) (G : Type*) [Field K] [AddCommGroup G] where
  Sec : G → K → Prop
  P : AddSubgroup G
  x : G → K
  sec_zero : ∀ E, Sec E 0
  sec_one : Sec 0 1
  sec_add : ∀ E a b, Sec E a → Sec E b → Sec E (a + b)
  sec_mul : ∀ E F a b, Sec E a → Sec F b → Sec (E + F) (a * b)
  x_ne : ∀ g, x g ≠ 0
  x_add : ∀ g ∈ P, ∀ h ∈ P, x (g + h) = x g * x h
  x_sec : ∀ g ∈ P, Sec (-g) (x g)

namespace Dat

section basic
variable {K : Type*} {G : Type*} [Field K] [AddCommGroup G] (D : Dat K G)

lemma x_zero : D.x 0 = 1 := by
  have h := D.x_add 0 D.P.zero_mem 0 D.P.zero_mem
  rw [add_zero] at h
  have h2 := D.x_ne 0
  field_simp at h
  exact h.symm

lemma x_nsmul (g : G) (hg : g ∈ D.P) (n : ℕ) : D.x (n • g) = D.x g ^ n := by
  induction n with
  | zero => simp [D.x_zero]
  | succ n ih => rw [succ_nsmul, D.x_add _ (D.P.nsmul_mem hg n) _ hg, ih, pow_succ]

def Good (q : ℕ) (E0 : G) (c0 : K) (φ : K →+ K) : Prop :=
  φ 1 = 1 ∧ (∀ a b : K, φ (a ^ q * b) = a * φ b) ∧
    ∀ E s, D.Sec (E0 + q • E) s → D.Sec E (φ (s / c0))

lemma sec_pow (E : G) (s : K) (h : D.Sec E s) (n : ℕ) : D.Sec (n • E) (s ^ n) := by
  induction n with
  | zero => simpa using D.sec_one
  | succ n ih => rw [succ_nsmul, pow_succ]; exact D.sec_mul _ _ _ _ ih h

lemma good_iter {p e : ℕ} {E0 : G} {c0 : K} (hc : c0 ≠ 0) (hs : D.Sec E0 c0) {φ : K →+ K}
    (h : D.Good (p ^ e) E0 c0 φ) (n : ℕ) : ∃ ψ, D.Good (p ^ (e * (n + 1))) E0 c0 ψ := by
  induction n with
  | zero => exact ⟨φ, by simpa using h⟩
  | succ n ih =>
    obtain ⟨ψ, h1, h2, h3⟩ := ih
    refine ⟨ψ.comp φ, ?_, ?_, ?_⟩
    · simp [h.1, h1]
    · intro a b
      have : a ^ p ^ (e * (n + 1 + 1)) = (a ^ p ^ (e * (n + 1))) ^ (p ^ e) := by
        rw [← pow_mul, ← pow_add]; ring_nf
      simp only [AddMonoidHom.comp_apply]
      rw [this, h.2.1, h2]
    · intro E s hsE
      have e1 : p ^ (e * (n + 1 + 1)) • E = p ^ e • (p ^ (e * (n + 1)) • E) := by
        rw [← mul_nsmul', ← pow_add]; ring_nf
      rw [e1] at hsE
      have h4 := h.2.2 _ _ hsE
      have h5 := D.sec_mul _ _ _ _ hs h4
      have h6 := h3 _ _ h5
      simpa [mul_div_cancel_left₀ _ hc] using h6

end basic

section main
variable {K : Type*} {G : Type*} [Field K] [AddCommGroup G] (D : Dat K G)
  {A R : Type*} [CommRing A] [CommRing R] (ι : A →+* AddMonoidAlgebra K G)
  (hι : Function.Injective ι)
  (hA : ∀ r : AddMonoidAlgebra K G, (∃ a, ι a = r) ↔ ∀ E, D.Sec E (r.coeff E))
  (π : A →+* R) (hπ : Function.Surjective π)
  (hker : RingHom.ker π = Ideal.span
    {a | ∃ g ∈ D.P, ι a = 1 - AddMonoidAlgebra.single (-g) (D.x g)})

include hA in
lemma exists_mon (E : G) (s : K) (h : D.Sec E s) : ∃ a, ι a = AddMonoidAlgebra.single E s := by
  classical
  rw [hA]
  intro F
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hF
  · exact hF ▸ h
  · exact D.sec_zero _

open Classical in
noncomputable def mon (E : G) (s : K) : A :=
  if h : ∃ a, ι a = AddMonoidAlgebra.single E s then h.choose else 0

include hA in
lemma ι_mon {E : G} {s : K} (h : D.Sec E s) : ι (mon ι E s) = AddMonoidAlgebra.single E s := by
  have h' := D.exists_mon ι hA E s h
  rw [mon, dif_pos h']
  exact h'.choose_spec

include hA hι in
lemma mon_zero (E : G) : mon ι E 0 = 0 := by
  apply hι
  rw [D.ι_mon ι hA (D.sec_zero E)]
  simp

include hA hι in
lemma mon_one : mon ι 0 1 = 1 := by
  apply hι
  rw [D.ι_mon ι hA D.sec_one, map_one, AddMonoidAlgebra.one_def]

include hA hι in
lemma mon_add {E : G} {s t : K} (h : D.Sec E s) (h' : D.Sec E t) :
    mon ι E (s + t) = mon ι E s + mon ι E t := by
  apply hι
  rw [map_add, D.ι_mon ι hA h, D.ι_mon ι hA h', D.ι_mon ι hA (D.sec_add _ _ _ h h'),
    AddMonoidAlgebra.single_add]

include hA hι in
lemma mon_mul {E F : G} {s t : K} (h : D.Sec E s) (h' : D.Sec F t) :
    mon ι (E + F) (s * t) = mon ι E s * mon ι F t := by
  apply hι
  rw [map_mul, D.ι_mon ι hA h, D.ι_mon ι hA h', D.ι_mon ι hA (D.sec_mul _ _ _ _ h h'),
    AddMonoidAlgebra.single_mul_single]

include hA hι in
lemma mon_pow {E : G} {s : K} (h : D.Sec E s) (n : ℕ) :
    mon ι (n • E) (s ^ n) = mon ι E s ^ n := by
  induction n with
  | zero => simpa using D.mon_one ι hι hA
  | succ n ih =>
    rw [succ_nsmul, pow_succ, D.mon_mul ι hι hA (D.sec_pow _ _ h n) h, ih, pow_succ]

include hA hker hι in
lemma m_shift {E g : G} {s : K} (h : D.Sec E s) (hg : g ∈ D.P) :
    π (mon ι (E - g) (s * D.x g)) = π (mon ι E s) := by
  rw [sub_eq_add_neg, D.mon_mul ι hι hA h (D.x_sec g hg), map_mul]
  have : (1 - mon ι (-g) (D.x g)) ∈ RingHom.ker π := by
    rw [hker]
    refine Ideal.subset_span ⟨g, hg, ?_⟩
    rw [map_sub, map_one, D.ι_mon ι hA (D.x_sec g hg)]
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
  rw [← this, mul_one]

include hA hι in
lemma eq_sum (a : A) : a = ∑ E ∈ (ι a).coeff.support, mon ι E ((ι a).coeff E) := by
  apply hι
  rw [map_sum, Finset.sum_congr rfl
    (fun E _ => D.ι_mon ι hA ((hA (ι a)).1 ⟨a, rfl⟩ E))]
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single]
  exact (Finsupp.sum_single _).symm

include hA hι in
lemma ind {C : A → Prop} (h0 : C 0) (hadd : ∀ a b, C a → C b → C (a + b))
    (hm : ∀ E s, D.Sec E s → C (mon ι E s)) (a : A) : C a := by
  rw [D.eq_sum ι hι hA a]
  exact Finset.sum_induction _ C hadd h0 (fun E _ => hm _ _ ((hA (ι a)).1 ⟨a, rfl⟩ E))

variable (q : ℕ) (E0 : G) (c0 : K) (φ : K →+ K) (hφ : D.Good q E0 c0 φ)

noncomputable def T (E : G) (s : K) (g : G) : R :=
  π (mon ι g (φ (s / c0 * D.x (E - E0 - q • g))))

include hφ in
lemma secT {E g : G} {s : K} (h : D.Sec E s) (hg : E - E0 - q • g ∈ D.P) :
    D.Sec g (φ (s / c0 * D.x (E - E0 - q • g))) := by
  have h1 := D.sec_mul _ _ _ _ h (D.x_sec _ hg)
  have h2 : E + -(E - E0 - q • g) = E0 + q • g := by abel
  rw [h2] at h1
  have h3 := hφ.2.2 _ _ h1
  rwa [mul_div_right_comm] at h3

include hφ hA hker hι in
lemma T_inv {E g d : G} {s : K} (h : D.Sec E s) (hg : E - E0 - q • g ∈ D.P) (hd : d ∈ D.P) :
    D.T ι π q E0 c0 φ E s (g + d) = D.T ι π q E0 c0 φ E s g := by
  have hQ : E - E0 - q • (g + d) ∈ D.P := by
    have : E - E0 - q • (g + d) = E - E0 - q • g - q • d := by rw [nsmul_add]; abel
    rw [this]; exact D.P.sub_mem hg (D.P.nsmul_mem hd _)
  have e1 : D.x (E - E0 - q • g) = D.x d ^ q * D.x (E - E0 - q • (g + d)) := by
    rw [← D.x_nsmul d hd, ← D.x_add _ (D.P.nsmul_mem hd _) _ hQ]
    congr 1; rw [nsmul_add]; abel
  have h1 := D.m_shift ι hι hA π hker (D.secT q E0 c0 φ hφ h hQ) hd
  unfold T
  rw [← h1, e1, add_sub_cancel_right]
  congr 2
  rw [mul_comm _ (D.x d), ← hφ.2.1]
  congr 1; ring

variable (hfin : ∀ β : G ⧸ D.P, {α : G ⧸ D.P | q • α = β}.Finite)

noncomputable def F (E : G) (s : K) : R :=
  ∑ α ∈ (hfin (QuotientAddGroup.mk (E - E0))).toFinset, D.T ι π q E0 c0 φ E s α.out

lemma mem_fib {E : G} {α : G ⧸ D.P} :
    α ∈ (hfin (QuotientAddGroup.mk (E - E0))).toFinset ↔ E - E0 - q • α.out ∈ D.P := by
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  conv_lhs => rw [← QuotientAddGroup.out_eq' α]
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
  rw [sub_eq_neg_add _ (q • _)]


include hA hι in
lemma F_zero (E : G) : D.F ι π q E0 c0 φ hfin E 0 = 0 := by
  unfold F T
  simp [D.mon_zero ι hι hA]

include hA hι hφ in
lemma F_add {E : G} {s t : K} (h : D.Sec E s) (h' : D.Sec E t) :
    D.F ι π q E0 c0 φ hfin E (s + t) = D.F ι π q E0 c0 φ hfin E s + D.F ι π q E0 c0 φ hfin E t := by
  unfold F
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α hα => ?_
  replace hα := (D.mem_fib q E0 hfin).1 hα
  unfold T
  rw [← map_add, ← D.mon_add ι hι hA (D.secT q E0 c0 φ hφ h hα) (D.secT q E0 c0 φ hφ h' hα),
    ← map_add]
  congr 3; ring

noncomputable def Φf (a : A) : R :=
  ∑ E ∈ (ι a).coeff.support, D.F ι π q E0 c0 φ hfin E ((ι a).coeff E)

include hA hι in
lemma Φf_eq (a : A) (S : Finset G) (hS : (ι a).coeff.support ⊆ S) :
    D.Φf ι π q E0 c0 φ hfin a = ∑ E ∈ S, D.F ι π q E0 c0 φ hfin E ((ι a).coeff E) := by
  refine Finset.sum_subset hS fun E _ hE => ?_
  rw [Finsupp.notMem_support_iff.1 hE, D.F_zero ι hι hA]

include hA hι hφ in
lemma Φf_add (a b : A) : D.Φf ι π q E0 c0 φ hfin (a + b) =
    D.Φf ι π q E0 c0 φ hfin a + D.Φf ι π q E0 c0 φ hfin b := by
  classical
  let S := (ι a).coeff.support ∪ (ι b).coeff.support ∪ (ι (a + b)).coeff.support
  rw [D.Φf_eq ι hι hA π q E0 c0 φ hfin a S (fun x hx => by simp only [S, Finset.mem_union]; tauto),
    D.Φf_eq ι hι hA π q E0 c0 φ hfin b S (fun x hx => by simp only [S, Finset.mem_union]; tauto),
    D.Φf_eq ι hι hA π q E0 c0 φ hfin (a + b) S
      (fun x hx => by simp only [S, Finset.mem_union]; tauto), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact D.F_add ι hι hA π q E0 c0 φ hφ hfin ((hA (ι a)).1 ⟨a, rfl⟩ E) ((hA (ι b)).1 ⟨b, rfl⟩ E)

noncomputable def Φ : A →+ R :=
  AddMonoidHom.mk' (D.Φf ι π q E0 c0 φ hfin) (D.Φf_add ι hι hA π q E0 c0 φ hφ hfin)

lemma Φ_mon {E : G} {s : K} (h : D.Sec E s) :
    D.Φ ι hι hA π q E0 c0 φ hφ hfin (mon ι E s) = D.F ι π q E0 c0 φ hfin E s := by
  classical
  change D.Φf ι π q E0 c0 φ hfin (mon ι E s) = _
  rw [D.Φf_eq ι hι hA π q E0 c0 φ hfin _ {E}]
  · rw [D.ι_mon ι hA h]; simp
  · rw [D.ι_mon ι hA h, AddMonoidAlgebra.coeff_single]
    exact Finsupp.support_single_subset

lemma F_shift {E g : G} {s : K} (hg : g ∈ D.P) :
    D.F ι π q E0 c0 φ hfin (E - g) (s * D.x g) = D.F ι π q E0 c0 φ hfin E s := by
  unfold F
  have e : (QuotientAddGroup.mk (E - g - E0) : G ⧸ D.P) = QuotientAddGroup.mk (E - E0) := by
    rw [QuotientAddGroup.eq]
    have : -(E - g - E0) + (E - E0) = g := by abel
    rwa [this]
  have e' : (hfin (QuotientAddGroup.mk (E - g - E0))).toFinset =
      (hfin (QuotientAddGroup.mk (E - E0))).toFinset := by
    ext α; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, e]
  rw [e']
  refine Finset.sum_congr rfl fun α hα => ?_
  replace hα := (D.mem_fib q E0 hfin).1 hα
  unfold T
  have h2 : E - g - E0 - q • α.out = (E - E0 - q • α.out) - g := by abel
  have h3 : D.x (E - E0 - q • α.out) = D.x g * D.x (E - g - E0 - q • α.out) := by
    rw [← D.x_add _ hg _ (h2 ▸ D.P.sub_mem hα hg), h2]; congr 1; abel
  rw [h3]
  congr 3; ring

include hker in
lemma Φ_ker (a : A) (ha : π a = 0) : D.Φ ι hι hA π q E0 c0 φ hφ hfin a = 0 := by
  have ha' : a ∈ RingHom.ker π := ha
  rw [hker] at ha'
  suffices h : ∀ b, D.Φ ι hι hA π q E0 c0 φ hφ hfin (b * a) = 0 by simpa using h 1
  induction ha' using Submodule.span_induction with
  | mem a h =>
    obtain ⟨g, hg, h⟩ := h
    have e : a = 1 - mon ι (-g) (D.x g) := by
      apply hι; rw [h, map_sub, map_one, D.ι_mon ι hA (D.x_sec g hg)]
    intro b
    induction b using D.ind ι hι hA with
    | h0 => simp
    | hadd a b h h' => rw [add_mul, map_add, h, h', add_zero]
    | hm E s hs =>
      rw [e, mul_sub, mul_one, map_sub, ← D.mon_mul ι hι hA hs (D.x_sec g hg), Φ_mon _ _ _ _ _ _ _ _ _ _ _ hs,
        Φ_mon _ _ _ _ _ _ _ _ _ _ _ (D.sec_mul _ _ _ _ hs (D.x_sec g hg)), ← sub_eq_add_neg, F_shift _ _ _ _ _ _ _ _ hg, sub_self]
  | zero => simp
  | add a b _ _ h h' => intro c; rw [mul_add, map_add, h (by rw [← RingHom.mem_ker, hker]; assumption), h' (by rw [← RingHom.mem_ker, hker]; assumption), add_zero]
  | smul c a _ h => intro b; rw [smul_eq_mul, ← mul_assoc]; exact h (by rw [← RingHom.mem_ker, hker]; assumption) _

include hι hA hφ hker in
lemma F_mul {E E' : G} {s y : K} (h : D.Sec E s) (h' : D.Sec E' y) :
    D.F ι π q E0 c0 φ hfin (q • E' + E) (y ^ q * s) =
      π (mon ι E' y) * D.F ι π q E0 c0 φ hfin E s := by
  have hs' : D.Sec (q • E' + E) (y ^ q * s) := D.sec_mul _ _ _ _ (D.sec_pow _ _ h' q) h
  unfold F
  rw [Finset.mul_sum]
  symm
  have key : ∀ α : G ⧸ D.P, E - E0 - q • α.out ∈ D.P →
      (QuotientAddGroup.mk E' + α).out - (E' + α.out) ∈ D.P := by
    intro α _
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add,
      QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', sub_self]
  refine Finset.sum_bij' (fun α _ => QuotientAddGroup.mk E' + α)
    (fun α _ => α - QuotientAddGroup.mk E') ?_ ?_ ?_ ?_ ?_
  · intro α hα
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hα ⊢
    rw [nsmul_add, hα, ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add]
    congr 1; abel
  · intro α hα
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hα ⊢
    rw [nsmul_sub, hα, ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_sub]
    congr 1; abel
  · intro α _; simp
  · intro α _; simp
  · intro α hα
    replace hα := (D.mem_fib q E0 hfin).1 hα
    have hd := key α hα
    set d := (QuotientAddGroup.mk E' + α).out - (E' + α.out) with hdd
    have e1 : (QuotientAddGroup.mk E' + α).out = (E' + α.out) + d := by rw [hdd]; abel
    have e2 : q • E' + E - E0 - q • (E' + α.out) = E - E0 - q • α.out := by
      rw [nsmul_add]; abel
    rw [e1, D.T_inv ι hι hA π hker q E0 c0 φ hφ hs' (e2 ▸ hα) hd]
    unfold T
    rw [← map_mul, ← D.mon_mul ι hι hA h' (D.secT q E0 c0 φ hφ h hα), e2, ← hφ.2.1]
    congr 3; ring

include hker in
lemma Φ_mul (hq : ∀ a b : A, (a + b) ^ q = a ^ q + b ^ q) (hq0 : q ≠ 0) (a b : A) :
    D.Φ ι hι hA π q E0 c0 φ hφ hfin (a ^ q * b) = π a * D.Φ ι hι hA π q E0 c0 φ hφ hfin b := by
  induction a using D.ind ι hι hA with
  | h0 => simp [hq0]
  | hadd a a' h h' => rw [hq, add_mul, map_add, h, h', map_add, add_mul]
  | hm E' y hy =>
    induction b using D.ind ι hι hA with
    | h0 => simp
    | hadd a a' h h' => rw [mul_add, map_add, h, h', map_add, mul_add]
    | hm E s hs =>
      rw [← D.mon_pow ι hι hA hy, ← D.mon_mul ι hι hA (D.sec_pow _ _ hy q) hs,
        Φ_mon _ _ _ _ _ _ _ _ _ _ _ hs,
        Φ_mon _ _ _ _ _ _ _ _ _ _ _ (D.sec_mul _ _ _ _ (D.sec_pow _ _ hy q) hs),
        D.F_mul ι hι hA π hker q E0 c0 φ hφ hfin hs hy]

include hA hι hker hπ hφ in
/-- The descended map on the quotient. -/
lemma exists_desc (hq : ∀ a b : A, (a + b) ^ q = a ^ q + b ^ q) (hq0 : q ≠ 0) :
    ∃ Ψ : R →+ R, (∀ a b, Ψ (a ^ q * b) = a * Ψ b) ∧
      ∀ a, Ψ (π a) = D.Φ ι hι hA π q E0 c0 φ hφ hfin a := by
  have hs := Function.surjInv_eq hπ
  have key : ∀ a b, π a = π b → D.Φ ι hι hA π q E0 c0 φ hφ hfin a =
      D.Φ ι hι hA π q E0 c0 φ hφ hfin b := by
    intro a b h
    rw [← sub_eq_zero, ← map_sub]
    exact D.Φ_ker ι hι hA π hker q E0 c0 φ hφ hfin _ (by rw [map_sub, h, sub_self])
  have h2 : ∀ a, D.Φ ι hι hA π q E0 c0 φ hφ hfin (Function.surjInv hπ (π a)) =
      D.Φ ι hι hA π q E0 c0 φ hφ hfin a := fun a => key _ _ (hs _)
  refine ⟨AddMonoidHom.mk' (fun r => D.Φ ι hι hA π q E0 c0 φ hφ hfin (Function.surjInv hπ r)) ?_,
    ?_, h2⟩
  · intro a b
    rw [← map_add]
    exact key _ _ (by rw [map_add, hs, hs, hs])
  · intro a b
    obtain ⟨a, rfl⟩ := hπ a
    obtain ⟨b, rfl⟩ := hπ b
    rw [← map_pow, ← map_mul]
    change D.Φ ι hι hA π q E0 c0 φ hφ hfin _ = _ * D.Φ ι hι hA π q E0 c0 φ hφ hfin _
    rw [h2, h2, D.Φ_mul ι hι hA π hker q E0 c0 φ hφ hfin hq hq0]

include hι hA hφ hker in
/-- Value at the leading term. -/
lemma F_lead (hc : c0 ≠ 0) (hs : D.Sec E0 c0) (hq0 : 0 < q)
    (htor : ∀ g n, 0 < n → n • g ∈ D.P → ∀ s, s ≠ 0 → D.Sec g s → g ∈ D.P) :
    D.F ι π q E0 c0 φ hfin E0 c0 = 1 := by
  unfold F
  rw [Finset.sum_eq_single (0 : G ⧸ D.P)]
  · have h0 : (0 : G ⧸ D.P).out ∈ D.P := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.out_eq']
    have h1 := D.T_inv ι hι hA π hker q E0 c0 φ hφ (g := 0) (d := (0 : G ⧸ D.P).out) hs
      (by simp [D.P.zero_mem]) h0
    rw [zero_add] at h1
    rw [h1]
    unfold T
    simp [D.x_zero, div_self hc, hφ.1, D.mon_one ι hι hA]
  · intro α hα hne
    replace hα := (D.mem_fib q E0 hfin).1 hα
    unfold T
    have h1 := D.secT q E0 c0 φ hφ hs hα
    by_contra hcon
    apply hne
    have h2 : φ (c0 / c0 * D.x (E0 - E0 - q • α.out)) ≠ 0 := by
      intro h; rw [h, D.mon_zero ι hι hA, map_zero] at hcon; exact hcon rfl
    have h3 : q • α.out ∈ D.P := by
      have := D.P.neg_mem hα
      simpa using this
    have := htor _ q hq0 h3 _ h2 h1
    rw [← QuotientAddGroup.out_eq' α, QuotientAddGroup.eq_zero_iff]
    exact this
  · intro h
    exact absurd (by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; simp) h

end main

/-- Large multiples miss a nonzero element. -/
lemma no_div {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N] (b : N)
    (hb : b ≠ 0) : ∀ᶠ q : ℕ in Filter.atTop, ∀ z : N, q • z ≠ b := by
  let B := Module.Free.chooseBasis ℤ N
  obtain ⟨i, hi⟩ : ∃ i, B.repr b i ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (B.repr.injective (by ext i; simpa using h i))
  filter_upwards [Filter.eventually_gt_atTop (B.repr b i).natAbs] with q hq z hz
  have h1 : B.repr b i = q * B.repr z i := by rw [← hz]; simp
  rw [h1, Int.natAbs_mul, Int.natAbs_natCast] at hq
  have h2 : B.repr z i ≠ 0 := by
    intro h; apply hi; rw [h1, h, mul_zero]
  have := Int.natAbs_pos.2 h2
  nlinarith

lemma fib_finite {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] (q : ℕ) (hq : 0 < q) (β : N) :
    {α : N | q • α = β}.Finite := by
  let H : Submodule ℤ N := LinearMap.ker (LinearMap.lsmul ℤ N (q : ℤ))
  have hf : Finite H := by
    have : Module.Finite ℤ H := inferInstance
    refine Module.finite_of_fg_torsion H ?_
    rintro ⟨x, hx⟩
    refine ⟨⟨(q : ℤ), ?_⟩, ?_⟩
    · rw [mem_nonZeroDivisors_iff_ne_zero]; exact_mod_cast hq.ne'
    · apply Subtype.ext
      exact hx
  rcases Set.eq_empty_or_nonempty {α : N | q • α = β} with h | ⟨a, ha⟩
  · rw [h]; exact Set.finite_empty
  · refine (Set.finite_range (fun h : H => (h : N) + a)).subset ?_
    intro x hx
    refine ⟨⟨x - a, ?_⟩, by simp⟩
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, smul_sub]
    simp only [Set.mem_ofPred_eq] at ha hx
    rw [natCast_zsmul, natCast_zsmul, ha, hx, sub_self]

end Dat
lemma Dat.alg_main {K : Type*} {G : Type*} [Field K] [AddCommGroup G] [Module.Finite ℤ G]
    (D : Dat K G) {A R : Type*} [CommRing A] [CommRing R] (ι : A →+* AddMonoidAlgebra K G)
    (hι : Function.Injective ι)
    (hA : ∀ r : AddMonoidAlgebra K G, (∃ a, ι a = r) ↔ ∀ E, D.Sec E (r.coeff E))
    (π : A →+* R) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span
      {a | ∃ g ∈ D.P, ι a = 1 - AddMonoidAlgebra.single (-g) (D.x g)})
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hfrob : ∀ E0 c0, c0 ≠ 0 → D.Sec E0 c0 → ∃ (e : ℕ) (φ : K →+ K), 0 < e ∧ D.Good (p ^ e) E0 c0 φ)
    (htor : ∀ g n, 0 < n → n • g ∈ D.P → ∀ s, s ≠ 0 → D.Sec g s → g ∈ D.P)
    (c : R) (hc : c ∈ nonZeroDivisors R) :
    ∃ (e : ℕ) (φ : R →+ R), 0 < e ∧ φ c = 1 ∧ ∀ a b : R, φ (a ^ (p ^ e) * b) = a * φ b := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨1, 0, one_pos, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have hp : p.Prime := Fact.out
  have hG : ∀ a E, D.Sec E ((ι a).coeff E) := fun a => (hA (ι a)).1 ⟨a, rfl⟩
  let Q := G ⧸ D.P
  let N := Q ⧸ Submodule.torsion ℤ Q
  let u : G →ₗ[ℤ] Q := (QuotientAddGroup.mk' D.P).toIntLinearMap
  have : Module.Finite ℤ Q := Module.Finite.of_surjective u (QuotientAddGroup.mk'_surjective _)
  let w : Q →ₗ[ℤ] N := (Submodule.torsion ℤ Q).mkQ
  have : Module.Free ℤ N := Module.free_of_finite_type_torsion_free'
  have hw : Function.Surjective (w.comp u) :=
    (Submodule.mkQ_surjective _).comp (QuotientAddGroup.mk'_surjective _)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (w.comp u) LinearMap.id hw
  have hσ' : ∀ z, w (u (σ z)) = z := fun z => LinearMap.congr_fun hσ z
  let AB : Subring A :=
    { carrier := {a | ∀ E, (ι a).coeff E ≠ 0 → E ∈ LinearMap.range σ}
      zero_mem' := by intro E h; simp at h
      one_mem' := by
        intro E h
        rw [map_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply] at h
        split_ifs at h with h1
        · rw [← h1]; exact Submodule.zero_mem _
        · exact absurd rfl h
      add_mem' := by
        intro a b ha hb E h
        by_cases h1 : (ι a).coeff E = 0
        · by_cases h2 : (ι b).coeff E = 0
          · rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero] at h
            exact absurd rfl h
          · exact hb E h2
        · exact ha E h1
      neg_mem' := by
        intro a ha E h
        apply ha E
        rw [map_neg] at h
        simpa using h
      mul_mem' := by
        intro a b ha hb E h
        rw [map_mul] at h
        have h1 := AddMonoidAlgebra.support_coeff_mul_subset (ι a) (ι b) (Finsupp.mem_support_iff.2 h)
        obtain ⟨F, hF, F', hF', rfl⟩ := Finset.mem_add.1 h1
        exact Submodule.add_mem _ (ha _ (Finsupp.mem_support_iff.1 hF))
          (hb _ (Finsupp.mem_support_iff.1 hF')) }
  let RB : Subring R := AB.map π
  have hint : ∀ a, IsIntegral RB (π a) := by
    intro a
    induction a using D.ind ι hι hA with
    | h0 => rw [map_zero]; exact isIntegral_zero
    | hadd a b h h' => rw [map_add]; exact h.add h'
    | hm E s hs =>
      let t := E - σ (w (u E))
      have ht : w (u t) = 0 := by simp only [t, map_sub, hσ', sub_self]
      have ht2 : u t ∈ Submodule.torsion ℤ Q := (Submodule.Quotient.mk_eq_zero _).1 ht
      obtain ⟨⟨n, hn⟩, hnt⟩ := (Submodule.mem_torsion_iff _).1 ht2
      have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
      have hnt1 : u (n • t) = 0 := by rw [map_smul]; exact hnt
      have hnt2 : n • t ∈ D.P := (QuotientAddGroup.eq_zero_iff _).1 hnt1
      have hnt3 : n.natAbs • t ∈ D.P := by
        rcases Int.natAbs_eq n with h | h
        · rw [h, natCast_zsmul] at hnt2; exact hnt2
        · rw [h, neg_smul, natCast_zsmul] at hnt2; exact (D.P.neg_mem_iff).1 hnt2
      refine IsIntegral.of_pow (Int.natAbs_pos.2 hn0) ?_
      have hs' := D.sec_pow _ _ hs n.natAbs
      rw [← map_pow, ← D.mon_pow ι hι hA hs, ← D.m_shift ι hι hA π hker hs' hnt3]
      have hs2 := D.sec_mul _ _ _ _ hs' (D.x_sec _ hnt3)
      rw [← sub_eq_add_neg] at hs2
      have hmem : π (Dat.mon ι (n.natAbs • E - n.natAbs • t) (s ^ n.natAbs * D.x (n.natAbs • t)))
          ∈ RB := by
        refine ⟨_, ?_, rfl⟩
        intro F hF
        rw [D.ι_mon ι hA hs2, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hF
        split_ifs at hF with h1
        · rw [← h1]
          refine ⟨n.natAbs • w (u E), ?_⟩
          rw [map_nsmul, ← nsmul_sub]
          congr 1
          simp only [t]; abel
        · exact absurd rfl hF
      exact isIntegral_algebraMap (R := RB) (x := ⟨_, hmem⟩)
  obtain ⟨c', rfl⟩ := hπ c
  obtain ⟨⟨r, a, haB, rfl⟩, hr, d, hd⟩ := (hint c').isAlgebraic.exists_nonzero_dvd hc
  replace hd : π a = π c' * d := hd
  have ha0 : ι a ≠ 0 := by
    intro h
    apply hr
    have : a = 0 := hι (by rw [h, map_zero])
    apply Subtype.ext
    change π a = 0
    rw [this, map_zero]
  obtain ⟨E0, hE0⟩ : ∃ E0, (ι a).coeff E0 ≠ 0 := by
    by_contra h
    push Not at h
    apply ha0
    apply AddMonoidAlgebra.coeff_injective
    ext E; exact h E
  obtain ⟨e, φ0, he, hφ0⟩ := hfrob E0 _ hE0 (hG a E0)
  have hev : ∀ᶠ q : ℕ in Filter.atTop, ∀ E ∈ (ι a).coeff.support, E ≠ E0 →
      ∀ z : N, q • z ≠ w (u (E - E0)) := by
    rw [Filter.eventually_all_finset]
    intro E hE
    by_cases h : E = E0
    · exact Filter.Eventually.of_forall fun q h' => absurd h h'
    · have h1 : w (u (E - E0)) ≠ 0 := by
        intro h2
        apply h
        obtain ⟨z, rfl⟩ := haB E (Finsupp.mem_support_iff.1 hE)
        obtain ⟨z0, hz0⟩ := haB E0 hE0
        rw [← hz0, map_sub, map_sub, hσ', hσ', sub_eq_zero] at h2
        rw [h2, hz0]
      filter_upwards [Dat.no_div _ h1] with q hq _ using hq
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨φ, hφ⟩ := D.good_iter hE0 (hG a E0) hφ0 M
  have hqM : M ≤ p ^ (e * (M + 1)) := by
    have h1 : e * (M + 1) < p ^ (e * (M + 1)) := Nat.lt_pow_self hp.one_lt
    nlinarith
  have hq0 : 0 < p ^ (e * (M + 1)) := pow_pos hp.pos _
  have hMq := hM _ hqM
  have hfin : ∀ β : G ⧸ D.P, {α : G ⧸ D.P | p ^ (e * (M + 1)) • α = β}.Finite :=
    fun β => Dat.fib_finite _ hq0 β
  have hch : CharP (AddMonoidAlgebra K G) p :=
    charP_of_injective_algebraMap (algebraMap K (AddMonoidAlgebra K G)).injective p
  have hadd : ∀ a b : A, (a + b) ^ p ^ (e * (M + 1)) =
      a ^ p ^ (e * (M + 1)) + b ^ p ^ (e * (M + 1)) := by
    intro a b
    apply hι
    simp only [map_add, map_pow]
    exact add_pow_char_pow _ _ _ _
  obtain ⟨Ψ, h1, h2⟩ := D.exists_desc ι hι hA π hπ hker _ E0 _ φ hφ hfin hadd hq0.ne'
  refine ⟨e * (M + 1), Ψ.comp (AddMonoidHom.mulLeft d), by positivity, ?_, ?_⟩
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mul_comm d, ← hd, h2]
    change ∑ E ∈ (ι a).coeff.support, D.F ι π _ E0 _ φ hfin E ((ι a).coeff E) = 1
    rw [Finset.sum_eq_single E0]
    · exact D.F_lead ι hι hA π hker _ E0 _ φ hφ hfin hE0 (hG a E0) hq0 htor
    · intro E hE hne
      unfold Dat.F
      apply Finset.sum_eq_zero
      intro α hα
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hα
      exact absurd (by rw [← map_nsmul, hα]; rfl) (hMq E hE hne (w α))
    · intro h; exact absurd (Finsupp.mem_support_iff.2 hE0) h
  · intro x y
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
    rw [← h1]; congr 1; ring

section comm
variable {O K : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

lemma no_unit {t : O} (h : Ideal.span {t} = IsLocalRing.maximalIdeal O) : ¬ IsUnit t := by
  intro hu
  rw [Ideal.span_singleton_eq_top.2 hu] at h
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top h.symm

lemma ord_nonneg {t : O} (h : Ideal.span {t} = IsLocalRing.maximalIdeal O) (h0 : t ≠ 0)
    (v : Oˣ) (n : ℤ) :
    0 ≤ n ↔ algebraMap O K t ^ n * algebraMap O K v ∈ Set.range (algebraMap O K) := by
  have hT : algebraMap O K t ≠ 0 := by
    simpa using h0
  constructor
  · intro hn
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact ⟨t ^ m * v, by simp⟩
  · rintro ⟨r, hr⟩
    by_contra hn
    push Not at hn
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
    have hn' : n = -((m + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [hn', zpow_neg, zpow_natCast, eq_comm, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hT),
      ← map_pow, ← map_mul] at hr
    have hr' := IsFractionRing.injective O K hr
    apply no_unit h
    refine isUnit_of_dvd_unit ?_ v.isUnit
    rw [hr', pow_succ]
    exact ⟨t ^ m * r, by ring⟩

lemma ord_t {t t' : O} (h : Ideal.span {t} = IsLocalRing.maximalIdeal O) (h0 : t ≠ 0)
    (h' : Ideal.span {t'} = IsLocalRing.maximalIdeal O) (v : Oˣ) (n : ℤ)
    (e : algebraMap O K t' = algebraMap O K t ^ n * algebraMap O K v) : n = 1 := by
  have hT : algebraMap O K t ≠ 0 := by
    simpa using h0
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.1 (h.trans h'.symm)
  rw [← hw, map_mul] at e
  have e1 : algebraMap O K t ^ (n - 1) * algebraMap O K v = algebraMap O K w := by
    rw [zpow_sub_one₀ hT, mul_right_comm, ← e]; field_simp
  have e2 : algebraMap O K t ^ (1 - n) * algebraMap O K w = algebraMap O K v := by
    rw [← e1, ← mul_assoc, ← zpow_add₀ hT]; simp
  have h1 := (ord_nonneg (K := K) h h0 v (n - 1)).2 ⟨_, e1.symm⟩
  have h2 := (ord_nonneg (K := K) h h0 w (1 - n)).2 ⟨_, e2.symm⟩
  omega

/-- A noetherian normal local domain whose maximal ideal is the denominator ideal of an
element outside is a discrete valuation ring. -/
lemma dim_one [IsNoetherianRing O] [IsIntegrallyClosed O] (h : K)
    (h1 : h ∉ Set.range (algebraMap O K))
    (h2 : ∀ t ∈ IsLocalRing.maximalIdeal O, algebraMap O K t * h ∈ Set.range (algebraMap O K)) :
    ringKrullDim O = 1 := by
  have hnf : ¬ IsField O := by
    intro hf
    apply h1
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) h
    obtain ⟨c, hc⟩ := hf.mul_inv_cancel (nonZeroDivisors.ne_zero hb)
    refine ⟨a * c, ?_⟩
    have hb' : algebraMap O K b ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
    rw [eq_div_iff hb', ← map_mul, mul_assoc, mul_comm c, hc, mul_one]
  have hne : IsLocalRing.maximalIdeal O ≠ ⊥ := by
    intro h; exact hnf (IsLocalRing.isField_iff_maximalIdeal_eq.2 h)
  by_cases hc : ∀ t ∈ IsLocalRing.maximalIdeal O, ∃ r ∈ IsLocalRing.maximalIdeal O,
      algebraMap O K r = algebraMap O K t * h
  · exfalso
    apply h1
    have hi : IsIntegral O h := by
      refine isIntegral_of_smul_mem_submodule (M := K)
        (Submodule.map (Algebra.linearMap O K) (IsLocalRing.maximalIdeal O)) ?_ ?_ h ?_
      · intro hb
        apply hne
        rw [eq_bot_iff]
        intro x hx
        have := Submodule.mem_map_of_mem (f := Algebra.linearMap O K) hx
        rw [hb, Submodule.mem_bot, Algebra.linearMap_apply] at this
        simpa using this
      · exact Submodule.FG.map _ (IsNoetherian.noetherian _)
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨r, hr, e⟩ := hc t ht
        exact ⟨r, hr, by rw [Algebra.linearMap_apply, e, Algebra.linearMap_apply, smul_eq_mul, mul_comm]⟩
    exact IsIntegrallyClosed.isIntegral_iff.1 hi
  · push Not at hc
    obtain ⟨t, ht, hc⟩ := hc
    obtain ⟨v, hv⟩ := h2 t ht
    have hvu : IsUnit v := by
      by_contra hv'
      exact hc v ((IsLocalRing.mem_maximalIdeal _).2 hv') hv
    obtain ⟨v, rfl⟩ := hvu
    have hvK : algebraMap O K v ≠ 0 := by simp
    have hh : h ≠ 0 := by rintro rfl; rw [mul_zero] at hv; exact hvK hv
    have hp : (IsLocalRing.maximalIdeal O).IsPrincipal := by
      refine ⟨t, le_antisymm ?_ ?_⟩
      · intro z hz
        obtain ⟨w, hw⟩ := h2 z hz
        refine Ideal.mem_span_singleton'.2 ⟨w * ↑v⁻¹, ?_⟩
        apply IsFractionRing.injective O K
        have h3 : algebraMap O K (↑v⁻¹ : O) * algebraMap O K v = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        apply mul_right_cancel₀ hh
        rw [map_mul, map_mul, hw]
        calc _ = algebraMap O K z * h * (algebraMap O K (↑v⁻¹ : O) * (algebraMap O K t * h)) := by ring
          _ = _ := by rw [← hv, h3, mul_one]
      · exact (Ideal.span_singleton_le_iff_mem _).2 ht
    have : IsPrincipalIdealRing O := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := O)).out 4 0).1 hp
    exact IsPrincipalIdealRing.ringKrullDim_eq_one O hnf

omit [IsDomain O] [IsLocalRing O] [IsFractionRing O K] in
/-- An associated prime of the denominators of an element. -/
lemma exists_assoc [IsNoetherianRing O] (a : K) (ha : a ∉ Set.range (algebraMap O K)) :
    ∃ P : Ideal O, P.IsPrime ∧ ∃ b : O, ∀ s, s ∈ P ↔
      algebraMap O K s * (algebraMap O K b * a) ∈ Set.range (algebraMap O K) := by
  let W := LinearMap.range (Algebra.linearMap O K)
  have hW : ∀ z : K, z ∈ W ↔ z ∈ Set.range (algebraMap O K) := fun z => Iff.rfl
  let M := Submodule.span O {(Submodule.Quotient.mk a : K ⧸ W)}
  let m : M := ⟨_, Submodule.mem_span_singleton_self _⟩
  have hm : m ≠ 0 := by
    intro h
    exact ha ((Submodule.Quotient.mk_eq_zero W).1 (congrArg Subtype.val h))
  obtain ⟨P, hP, -⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing O m hm
  obtain ⟨hP, ⟨z, hz⟩, hzP⟩ := isAssociatedPrime_iff.1 hP
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨P, hP, b, fun s => ?_⟩
  rw [hzP, Submodule.mem_colon_singleton, Submodule.mem_bot, ← hW, ← Submodule.Quotient.mk_eq_zero W,
    ← Subtype.val_inj]
  change s • b • (Submodule.Quotient.mk a : K ⧸ W) = 0 ↔ _
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Algebra.smul_def, Algebra.smul_def]

end comm

section geom
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}} [IsIntegral X]

lemma proj_proper {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (h : IsProjectiveVariety f) : IsProper f := by
  obtain ⟨n, i, hi, rfl⟩ := h
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  have h1 : Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)
      (MvPolynomial (Fin (n + 1)) k) :=
    RingHom.FiniteType.of_comp_finiteType (f := algebraMap k
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)) (by
      have h0 : (algebraMap (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)
          (MvPolynomial (Fin (n + 1)) k)).comp (algebraMap k
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)) =
          algebraMap k (MvPolynomial (Fin (n + 1)) k) := rfl
      have h3 : (algebraMap k (MvPolynomial (Fin (n + 1)) k)).FiniteType :=
        RingHom.finiteType_algebraMap.2 inferInstance
      rw [← h0] at h3
      exact h3)
  have h2 : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)))) := by
    apply IsClosedImmersion.spec_of_surjective
    rintro ⟨x, hx⟩
    have hx' := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).2 hx)
    exact ⟨_, Subtype.ext hx'.symm⟩
  infer_instance

lemma pd_eq {y y' : PrimeDivisor X} (h : y'.val ⤳ y.val) : y' = y := by
  have h1 := y.2
  have h2 := y'.2
  rw [ringKrullDim_stalk_eq_coheight] at h1 h2
  have h1' : Order.coheight y.val = 1 := by exact_mod_cast h1
  have h2' : Order.coheight y'.val = 1 := by exact_mod_cast h2
  have hle : y.val ≤ y'.val := Scheme.le_iff_specializes.2 h
  by_cases h3 : y'.val ≤ y.val
  · exact Subtype.ext (h.antisymm (Scheme.le_iff_specializes.1 h3)).eq
  · have := Order.coheight_strictAnti (lt_of_le_not_ge hle h3) (by rw [h2']; exact ENat.one_lt_top)
    rw [h1', h2'] at this
    exact absurd this (lt_irrefl _)

variable {div : DivisorMap X} (hdiv : IsPrincipalDivisorMap div)
include hdiv

lemma div_nonneg (y : PrimeDivisor X) (a : X.functionFieldˣ) :
    0 ≤ div (Additive.ofMul a) y ↔
      (a : X.functionField) ∈ Set.range (algebraMap (X.presheaf.stalk y.val) X.functionField) := by
  obtain ⟨t, v, h0, h, e⟩ := hdiv a y
  rw [e]
  exact ord_nonneg h h0 v _

lemma exists_div (y : PrimeDivisor X) (m : ℤ) :
    ∃ g : X.functionFieldˣ, div (Additive.ofMul g) y = m := by
  obtain ⟨t, v, h0, h, e⟩ := hdiv 1 y
  have hT : algebraMap (X.presheaf.stalk y.val) X.functionField t ≠ 0 := by
    intro h'
    exact h0 (IsFractionRing.injective (X.presheaf.stalk y.val) X.functionField
      (by rw [h', map_zero]))
  have h1 : div (Additive.ofMul (Units.mk0 _ hT)) y = 1 := by
    obtain ⟨t', v', h0', h', e'⟩ := hdiv (Units.mk0 _ hT) y
    exact ord_t h' h0' h v' _ e'
  refine ⟨(Units.mk0 _ hT) ^ m, ?_⟩
  rw [ofMul_zpow, map_zsmul, Finsupp.smul_apply, h1, smul_eq_mul, mul_one]

lemma mem_affine [IsLocallyNoetherian X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (a : X.functionFieldˣ)
    (ha : ∀ y, 0 ≤ div (Additive.ofMul a) y) (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    ∃ s : Γ(X, U), X.germToFunctionField U s = a := by
  have hN : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hF := functionField_isFractionRing_of_isAffineOpen X U hU
  by_contra hcon
  obtain ⟨P, hP, b, hb⟩ := exists_assoc (O := Γ(X, U)) (a : X.functionField) hcon
  have hy : hU.fromSpec (⟨P, hP⟩ : PrimeSpectrum Γ(X, U)) ∈ U := by
    have : hU.fromSpec (⟨P, hP⟩ : PrimeSpectrum Γ(X, U)) ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
    rwa [hU.range_fromSpec] at this
  generalize hydef : hU.fromSpec (⟨P, hP⟩ : PrimeSpectrum Γ(X, U)) = y at hy
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hy⟩ : U)
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk y) P := by
    subst hydef
    exact hU.isLocalization_stalk' ⟨P, hP⟩ hy
  have htow : IsScalarTower Γ(X, U) (X.presheaf.stalk y) X.functionField :=
    functionField_isScalarTower X U ⟨y, hy⟩
  have hNs : IsNoetherianRing (X.presheaf.stalk y) :=
    IsLocalization.isNoetherianRing P.primeCompl _ hN
  have := hn y
  have key : (algebraMap Γ(X, U) X.functionField b * a) ∉
      Set.range (algebraMap (X.presheaf.stalk y) X.functionField) := by
    rintro ⟨o, ho⟩
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl o
    apply s.2
    change (s : Γ(X, U)) ∈ P
    rw [hb]
    refine ⟨r, ?_⟩
    rw [← ho, IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk y) X.functionField s,
      ← map_mul, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm,
      IsLocalization.mk'_mul_cancel_right,
      ← IsScalarTower.algebraMap_apply]
  have hdim : ringKrullDim (X.presheaf.stalk y) = 1 := by
    refine dim_one (K := X.functionField) _ key ?_
    intro t ht
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl t
    have hr : r ∈ P := by
      by_contra hr
      exact (IsLocalRing.mem_maximalIdeal _).1 ht
        ((IsLocalization.AtPrime.isUnit_mk'_iff _ P r s).2 hr)
    obtain ⟨z, hz⟩ := (hb r).1 hr
    refine ⟨IsLocalization.mk' _ z s, ?_⟩
    have hs0 : algebraMap Γ(X, U) X.functionField s ≠ 0 := by
      intro h
      have : (s : Γ(X, U)) = 0 := IsFractionRing.injective Γ(X, U) X.functionField
        (by rw [h, map_zero])
      exact s.2 (by change (s : Γ(X, U)) ∈ P; rw [this]; exact P.zero_mem)
    have hmk : ∀ r : Γ(X, U), algebraMap Γ(X, U) X.functionField s *
        algebraMap (X.presheaf.stalk y) X.functionField (IsLocalization.mk' _ r s) =
        algebraMap Γ(X, U) X.functionField r := by
      intro r
      rw [IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk y) X.functionField s,
        ← map_mul, mul_comm, IsLocalization.mk'_spec,
        ← IsScalarTower.algebraMap_apply]
    apply mul_left_cancel₀ hs0
    rw [hmk, hz, ← hmk r]; ring
  obtain ⟨o, ho⟩ := (div_nonneg hdiv ⟨y, hdim⟩ a).1 (ha _)
  apply key
  refine ⟨algebraMap Γ(X, U) (X.presheaf.stalk y) b * o, ?_⟩
  rw [map_mul, ← IsScalarTower.algebraMap_apply]
  exact congrArg _ ho

omit hdiv in
lemma glue (a : X.functionField)
    (h : ∀ (U : X.Opens) (_ : IsAffineOpen U) [Nonempty U],
      ∃ s : Γ(X, U), X.germToFunctionField U s = a) [Nonempty (⊤ : X.Opens)] :
    ∃ s : Γ(X, ⊤), X.germToFunctionField ⊤ s = a := by
  have hc : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
    intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hxU⟩
  choose U hU hxU using hc
  have hne : ∀ x, Nonempty (U x) := fun x => ⟨⟨x, hxU x⟩⟩
  choose s hs using fun x => h (U x) (hU x)
  have hg : ∀ x, genericPoint X ∈ U x := fun x =>
    ((genericPoint_spec X).mem_open_set_iff (U x).isOpen).mpr (by simpa using hne x)
  have hs' : ∀ x, X.presheaf.germ (U x) (genericPoint X) (hg x) (s x) = a := hs
  obtain ⟨S, hS, -⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun x => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩) s (by
      intro x x'
      apply germ_injective_of_isIntegral X (genericPoint X) (U := U x ⊓ U x') ⟨hg x, hg x'⟩
      change X.presheaf.germ _ _ _ (X.presheaf.map _ _) = X.presheaf.germ _ _ _ (X.presheaf.map _ _)
      exact ((X.presheaf.germ_res_apply (Opens.infLELeft (U x) (U x')) (genericPoint X)
        ⟨hg x, hg x'⟩ (s x)).trans (hs' x)).trans
        ((X.presheaf.germ_res_apply (Opens.infLERight (U x) (U x')) (genericPoint X)
        ⟨hg x, hg x'⟩ (s x')).trans (hs' x')).symm)
  refine ⟨S, ?_⟩
  have x : X := genericPoint X
  rw [← hs' x, ← hS x]
  change _ = X.presheaf.germ _ _ _ (X.presheaf.map _ _)
  exact (X.presheaf.germ_res_apply (homOfLE le_top : U x ⟶ ⊤) (genericPoint X) (hg x) S).symm

lemma div_eq_zero {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (a : X.functionFieldˣ)
    (ha : ∀ y, 0 ≤ div (Additive.ofMul a) y) : div (Additive.ofMul a) = 0 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  obtain ⟨s, hs⟩ := glue (a : X.functionField)
    (fun U hU _ => mem_affine hdiv hn a ha U hU)
  have hf := isField_of_universallyClosed k f
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs
    exact a.ne_zero hs.symm
  obtain ⟨s', hs'⟩ := hf.mul_inv_cancel hs0
  have h1 : X.germToFunctionField ⊤ s' = (a⁻¹ : X.functionFieldˣ) := by
    rw [Units.val_inv_eq_inv_val, ← hs]
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, hs', map_one]
  ext y
  have h2 : 0 ≤ div (Additive.ofMul a⁻¹) y := by
    rw [div_nonneg hdiv, ← h1]
    exact ⟨X.presheaf.germ ⊤ y.val trivial s', Scheme.algebraMap_germ_eq_germToFunctionField _ _ _⟩
  rw [ofMul_inv, map_neg, Finsupp.neg_apply] at h2
  have := ha y
  rw [Finsupp.zero_apply]
  omega

end geom

section fin
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}} [IsIntegral X] {div : DivisorMap X}

def SecW (div : DivisorMap X) (E : WeilDivisor X) (s : X.functionField) : Prop :=
  ∀ (hs : s ≠ 0) (y : PrimeDivisor X), 0 ≤ div (Additive.ofMul (Units.mk0 s hs)) y + E y

lemma secW_iff (E : WeilDivisor X) (s : X.functionField) :
    SecW div E s ↔ ∀ x, IsSectionAt div E x s :=
  ⟨fun h _ hs y _ => h hs y, fun h hs y => h y.val hs y specializes_rfl⟩

lemma secW_range (hdiv : IsPrincipalDivisorMap div) (m : ℤ) (y : PrimeDivisor X)
    (g : X.functionFieldˣ) (hg : div (Additive.ofMul g) y = m) (s : X.functionField) :
    (∀ hs : s ≠ 0, 0 ≤ div (Additive.ofMul (Units.mk0 s hs)) y + m) ↔
      s * g ∈ Set.range (algebraMap (X.presheaf.stalk y.val) X.functionField) := by
  by_cases hs : s = 0
  · subst hs
    constructor
    · intro _; exact ⟨0, by simp⟩
    · intro _ h; exact absurd rfl h
  · have h1 := div_nonneg hdiv y (Units.mk0 s hs * g)
    rw [ofMul_mul, map_add, Finsupp.add_apply, hg, Units.val_mul, Units.val_mk0] at h1
    rw [← h1]
    exact ⟨fun h => h hs, fun h _ => h⟩

lemma secW_add (hdiv : IsPrincipalDivisorMap div) (E : WeilDivisor X) (a b : X.functionField)
    (ha : SecW div E a) (hb : SecW div E b) : SecW div E (a + b) := by
  intro hs y
  obtain ⟨g, hg⟩ := exists_div hdiv y (E y)
  refine (secW_range hdiv _ y g hg (a + b)).2 ?_ hs
  obtain ⟨r, hr⟩ := (secW_range hdiv _ y g hg a).1 (fun h => ha h y)
  obtain ⟨r', hr'⟩ := (secW_range hdiv _ y g hg b).1 (fun h => hb h y)
  exact ⟨r + r', by rw [map_add, hr, hr', add_mul]⟩

lemma secW_mul (E F : WeilDivisor X) (a b : X.functionField)
    (ha : SecW div E a) (hb : SecW div F b) : SecW div (E + F) (a * b) := by
  intro hs y
  have h1 := ha (left_ne_zero_of_mul hs) y
  have h2 := hb (right_ne_zero_of_mul hs) y
  have e : Units.mk0 (a * b) hs = Units.mk0 a (left_ne_zero_of_mul hs) *
      Units.mk0 b (right_ne_zero_of_mul hs) := Units.ext rfl
  rw [e, ofMul_mul, map_add, Finsupp.add_apply, Finsupp.add_apply]
  omega

lemma secW_one : SecW div 0 1 := by
  intro hs y
  have e : Units.mk0 (1 : X.functionField) hs = 1 := Units.ext rfl
  rw [e, ofMul_one, map_zero]
  simp

lemma secW_zero (E : WeilDivisor X) : SecW div E 0 := fun h => absurd rfl h

open Classical in
noncomputable def cx (L : AddSubgroup (WeilDivisor X)) (χ : CoxCharacter div L) (g : L) :
    X.functionFieldˣ :=
  if h : g ∈ CoxPrincipal div L then (χ ⟨g, h⟩).toMul else 1

lemma cx_mem (L : AddSubgroup (WeilDivisor X)) (χ : CoxCharacter div L) (g : L)
    (h : g ∈ CoxPrincipal div L) : cx L χ g = (χ ⟨g, h⟩).toMul := dif_pos h

noncomputable def dat (hdiv : IsPrincipalDivisorMap div) (L : AddSubgroup (WeilDivisor X))
    (χ : CoxCharacter div L) (hχ : IsCoxCharacter χ) : Dat X.functionField L where
  Sec E s := SecW div E.val s
  P := CoxPrincipal div L
  x g := (cx L χ g : X.functionFieldˣ)
  sec_zero E := secW_zero _
  sec_one := secW_one
  sec_add E a b := secW_add hdiv _ a b
  sec_mul E F a b := secW_mul _ _ a b
  x_ne g := Units.ne_zero _
  x_add g hg h hh := by
    rw [cx_mem L χ g hg, cx_mem L χ h hh, cx_mem L χ (g + h) (add_mem hg hh), ← Units.val_mul,
      ← toMul_add, ← map_add]
    rfl
  x_sec g hg := by
    intro hs y
    have e : Units.mk0 _ hs = cx L χ g := Units.ext rfl
    rw [e, cx_mem L χ g hg, ofMul_toMul, hχ]
    simp

lemma frob (hdiv : IsPrincipalDivisorMap div) (p : ℕ) (hF : GloballyFRegular p div)
    (E0 : WeilDivisor X) (c0 : X.functionField) (hc : c0 ≠ 0) (hs : SecW div E0 c0) :
    ∃ (e : ℕ) (φ : X.functionField →+ X.functionField), 0 < e ∧ φ 1 = 1 ∧
      (∀ a b, φ (a ^ (p ^ e) * b) = a * φ b) ∧
      ∀ (E : WeilDivisor X) s, SecW div (E0 + p ^ e • E) s → SecW div E (φ (s / c0)) := by
  obtain ⟨e, φ, he, h1, h2, h3⟩ := hF (div (Additive.ofMul (Units.mk0 c0 hc)) + E0)
    (fun y => by rw [Finsupp.add_apply]; exact hs hc y)
  refine ⟨e, φ, he, h1, h2, ?_⟩
  intro E s hsE hne y
  obtain ⟨g, hg⟩ := exists_div hdiv y (E y)
  have h4 : IsSectionAt div (div (Additive.ofMul (Units.mk0 c0 hc)) + E0) y.val
      ((g : X.functionField) ^ p ^ e * (s / c0)) := by
    intro hs0 y' hy'
    obtain rfl := pd_eq hy'
    have hs1 : s ≠ 0 := by rintro rfl; simp at hs0
    have e1 : Units.mk0 _ hs0 = g ^ p ^ e * (Units.mk0 s hs1 * (Units.mk0 c0 hc)⁻¹) := by
      apply Units.ext
      simp [div_eq_mul_inv]
    have h5 := hsE hs1 y'
    rw [Finsupp.add_apply, Finsupp.smul_apply] at h5
    rw [e1, ofMul_mul, ofMul_mul, ofMul_pow, ofMul_inv, map_add, map_add, map_nsmul, map_neg]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply]
    rw [hg]
    linarith
  have h6 := h3 _ _ h4
  rw [h2] at h6
  have hne' : (g : X.functionField) * φ (s / c0) ≠ 0 := mul_ne_zero g.ne_zero hne
  have h7 := h6 hne' y specializes_rfl
  have e2 : Units.mk0 _ hne' = g * Units.mk0 _ hne := Units.ext rfl
  rw [e2, ofMul_mul, map_add, Finsupp.add_apply, hg, Finsupp.zero_apply] at h7
  linarith

lemma tors {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdiv : IsPrincipalDivisorMap div)
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (g : WeilDivisor X) (n : ℕ)
    (hn0 : 0 < n) (hg : n • g ∈ div.range) (s : X.functionField) (hs : s ≠ 0)
    (hsec : SecW div g s) : g ∈ div.range := by
  obtain ⟨b, hb⟩ := hg
  have e : ∀ y, div (Additive.ofMul (Units.mk0 s hs ^ n * b.toMul)) y =
      n * (div (Additive.ofMul (Units.mk0 s hs)) y + g y) := by
    intro y
    rw [ofMul_mul, ofMul_pow, map_add, map_nsmul, ofMul_toMul, hb]
    simp [mul_add]
  have h0 := div_eq_zero hdiv f hn (Units.mk0 s hs ^ n * b.toMul)
    (fun y => by rw [e]; exact mul_nonneg (by positivity) (hsec hs y))
  refine ⟨Additive.ofMul (Units.mk0 s hs)⁻¹, ?_⟩
  ext y
  have h1 := e y
  rw [h0, Finsupp.zero_apply] at h1
  have h2 := (mul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast hn0.ne')
  rw [ofMul_inv, map_neg, Finsupp.neg_apply]
  linarith

lemma secW_const {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hdiv : IsPrincipalDivisorMap div) (c : k) :
    SecW div 0 ((fieldAlgebra f).algebraMap c) := by
  intro hs y
  rw [Finsupp.zero_apply, add_zero, div_nonneg hdiv]
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  exact ⟨X.presheaf.germ ⊤ y.val trivial (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) c),
    Scheme.algebraMap_germ_eq_germToFunctionField _ _ _⟩

lemma mem_alg {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hdiv : IsPrincipalDivisorMap div) (L : AddSubgroup (WeilDivisor X))
    (r : AddMonoidAlgebra X.functionField L) :
    r ∈ divisorSectionAlgebra f div L ↔ ∀ E, SecW div E.val (r.coeff E) := by
  classical
  letI := fieldAlgebra f
  constructor
  · intro hr
    have hr' : r ∈ Algebra.adjoin k {r | ∃ (D : L) (s : X.functionField),
      (∀ x : X, IsSectionAt div D.val x s) ∧ r = AddMonoidAlgebra.single D s} := hr
    induction hr' using Algebra.adjoin_induction with
    | mem r h =>
      obtain ⟨D, s, h, rfl⟩ := h
      intro E
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h1
      · rw [← h1]; exact (secW_iff _ _).2 h
      · exact secW_zero _
    | algebraMap c =>
      intro E
      have e : algebraMap k (AddMonoidAlgebra X.functionField L) c =
          AddMonoidAlgebra.single 0 ((fieldAlgebra f).algebraMap c) := rfl
      rw [e]
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h1
      · rw [← h1]; exact secW_const f hdiv c
      · exact secW_zero _
    | add a b ha hb h h' =>
      intro E
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact secW_add hdiv _ _ _ (h ha E) (h' hb E)
    | mul a b ha hb h h' =>
      intro E
      rw [AddMonoidAlgebra.mul_def, AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply]
      refine Finset.sum_induction _ (SecW div E.val) (secW_add hdiv _) (secW_zero _) ?_
      intro F _
      beta_reduce
      rw [AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply]
      refine Finset.sum_induction _ (SecW div E.val) (secW_add hdiv _) (secW_zero _) ?_
      intro F' _
      beta_reduce
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h1
      · rw [← h1]; exact secW_mul _ _ _ _ (h ha F) (h' hb F')
      · exact secW_zero _
  · intro h
    have e : r = ∑ E ∈ r.coeff.support, AddMonoidAlgebra.single E (r.coeff E) := by
      apply AddMonoidAlgebra.coeff_injective
      rw [AddMonoidAlgebra.coeff_sum]
      simp only [AddMonoidAlgebra.coeff_single]
      exact (Finsupp.sum_single _).symm
    rw [e]
    exact Subalgebra.sum_mem _ fun E _ =>
      Algebra.subset_adjoin ⟨E, _, (secW_iff _ _).1 (h E), rfl⟩

end fin

end OMA.P_mo_439303

namespace OMA.P_mo_439303
section last
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable {X : Scheme.{u}} [IsIntegral X] {div : DivisorMap X} {k : Type u} [Field k]
  (f : X ⟶ Spec (.of k))

noncomputable def incl (L : AddSubgroup (WeilDivisor X)) :
    divisorSectionAlgebra f div L →+* AddMonoidAlgebra X.functionField L :=
  letI := fieldAlgebra f
  (divisorSectionAlgebra f div L).toSubring.subtype

lemma incl_apply (L : AddSubgroup (WeilDivisor X)) (a : divisorSectionAlgebra f div L) :
    incl f L a = a.val := rfl

lemma incl_range (hdiv : IsPrincipalDivisorMap div) (L : AddSubgroup (WeilDivisor X))
    (χ : CoxCharacter div L) (hχ : IsCoxCharacter χ) (r : AddMonoidAlgebra X.functionField L) :
    (∃ a, incl (div := div) f L a = r) ↔ ∀ E, (dat hdiv L χ hχ).Sec E (r.coeff E) := by
  refine Iff.trans ?_ (mem_alg f hdiv L r)
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨r, h⟩, rfl⟩⟩

lemma cox_ker (hdiv : IsPrincipalDivisorMap div) (L : AddSubgroup (WeilDivisor X))
    (χ : CoxCharacter div L) (hχ : IsCoxCharacter χ) :
    RingHom.ker (Ideal.Quotient.mk (coxRelations f div L χ)) = Ideal.span
      {a | ∃ g ∈ (dat hdiv L χ hχ).P,
        incl f L a = 1 - AddMonoidAlgebra.single (-g) ((dat hdiv L χ hχ).x g)} := by
  rw [Ideal.mk_ker]
  unfold coxRelations
  congr 1
  ext r
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.1, g.2, ?_⟩
    refine Eq.trans hg ?_
    change _ = 1 - AddMonoidAlgebra.single (-g.1) (cx L χ g.1 : X.functionField)
    rw [cx_mem L χ g.1 g.2]
  · rintro ⟨g, hg, h⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    refine Eq.trans h ?_
    change 1 - AddMonoidAlgebra.single (-g) (cx L χ g : X.functionField) = _
    rw [cx_mem L χ g hg]

include f in
lemma charK (p : ℕ) [CharP k p] : CharP X.functionField p := by
  letI := fieldAlgebra f
  exact charP_of_injective_ringHom (algebraMap k X.functionField).injective p

omit [IsIntegral X] in
lemma finL (L : AddSubgroup (WeilDivisor X)) (gens : Finset (WeilDivisor X))
    (hg : L = AddSubgroup.closure ↑gens) : Module.Finite ℤ L := by
  rw [Module.Finite.iff_addGroup_fg]
  exact (AddGroup.fg_iff_addSubgroup_fg L).2 ⟨gens, hg.symm⟩

lemma frob' (hdiv : IsPrincipalDivisorMap div) (p : ℕ) (hF : GloballyFRegular p div)
    (L : AddSubgroup (WeilDivisor X)) (χ : CoxCharacter div L) (hχ : IsCoxCharacter χ)
    (E0 : L) (c0 : X.functionField) (hc0 : c0 ≠ 0) (hs : (dat hdiv L χ hχ).Sec E0 c0) :
      ∃ (e : ℕ) (φ : X.functionField →+ X.functionField), 0 < e ∧
        (dat hdiv L χ hχ).Good (p ^ e) E0 c0 φ := by
  obtain ⟨e, φ, he, h1, h2, h3⟩ := frob hdiv p hF E0.val c0 hc0 hs
  exact ⟨e, φ, he, h1, h2, fun E s h => h3 E.val s h⟩

lemma tors' [IsProper f] (hdiv : IsPrincipalDivisorMap div)
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (L : AddSubgroup (WeilDivisor X)) (χ : CoxCharacter div L) (hχ : IsCoxCharacter χ)
    (g : L) (n : ℕ) (hn0 : 0 < n) (hg : n • g ∈ (dat hdiv L χ hχ).P) (s : X.functionField)
    (hs : s ≠ 0) (hsec : (dat hdiv L χ hχ).Sec g s) : g ∈ (dat hdiv L χ hχ).P :=
  tors f hdiv hn g.val n hn0 hg s hs hsec

lemma quot_main {K : Type*} {G : Type*} [Field K] [AddCommGroup G] [Module.Finite ℤ G]
    (D : Dat K G) {A : Type u} [CommRing A] (ι : A →+* AddMonoidAlgebra K G)
    (hι : Function.Injective ι)
    (hA : ∀ r : AddMonoidAlgebra K G, (∃ a, ι a = r) ↔ ∀ E, D.Sec E (r.coeff E))
    (I : Ideal A) (hker : RingHom.ker (Ideal.Quotient.mk I) = Ideal.span
      {a | ∃ g ∈ D.P, ι a = 1 - AddMonoidAlgebra.single (-g) (D.x g)})
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hfrob : ∀ E0 c0, c0 ≠ 0 → D.Sec E0 c0 → ∃ (e : ℕ) (φ : K →+ K), 0 < e ∧ D.Good (p ^ e) E0 c0 φ)
    (htor : ∀ g n, 0 < n → n • g ∈ D.P → ∀ s, s ≠ 0 → D.Sec g s → g ∈ D.P) :
    StronglyFRegular p (A ⧸ I) := fun c hc =>
  Dat.alg_main D ι hι hA (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective hker p hfrob htor c hc

lemma cox_main (p : ℕ) [Fact p.Prime] [CharP k p] [IsProper f]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hdiv : IsPrincipalDivisorMap div) (hF : GloballyFRegular p div)
    (L : AddSubgroup (WeilDivisor X)) (χ : CoxCharacter div L) (hχ : IsCoxCharacter χ)
    (hL : IsCoxLattice div L) : StronglyFRegular p (coxRing f div L χ) := by
  have hch : CharP X.functionField p := charK f p
  obtain ⟨⟨gens, hg⟩, -⟩ := hL
  have hfg : Module.Finite ℤ L := finL L gens hg
  have h1 := incl_range f hdiv L χ hχ
  have h2 := cox_ker f hdiv L χ hχ
  have h3 := frob' hdiv p hF L χ hχ
  have h4 := tors' f hdiv hn L χ hχ
  have h5 : Function.Injective (incl (div := div) f L) := Subtype.val_injective
  exact quot_main (dat hdiv L χ hχ) (incl f L) h5 h1 (coxRelations f div L χ) h2 p h3 h4

end last
end OMA.P_mo_439303

open AlgebraicGeometry CategoryTheory TopologicalSpace OMA.P_mo_439303 in
theorem OMA.solution : type_of% @OMA.S_mo_439303.main := by
  intro k _ _ p _ _ X _ f div L χ hproj hn hdiv _ hF _ hL hχ _
  have hprop := proj_proper f hproj
  exact cox_main f p hn hdiv hF L χ hχ hL
