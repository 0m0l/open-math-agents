import OMAReductions.R_mo_491716_R1_H1_R2

-- Step mo-491716.R1.H1.R2.H1: hypothesis H1 of reduction mo-491716.R1.H1.R2
-- Credit: @survexman

/-!
Each normalized ratio of the linear factors X+i (poles S with s elements, a numerator of
degree p-j avoiding S, j-s extra pole multiplicities) is sent to its exponent sum modulo u,
using that the Artin root satisfies theta^(p^i) = theta+i. Two ratios with the same image give
monic products of degree p whose difference is divisible by X^p-X-1 and of lower degree, hence
equal; comparing roots recovers the ratio. The sum in H1 is the number of such ratios.
-/

open Polynomial

namespace OMA.P_mo_491716_R1_H1_R2_H1


variable {p : ℕ} [hp : Fact p.Prime]

/-- Sum of `p^i` over a multiset of indices. -/
def E (p : ℕ) (M : Multiset (Fin p)) : ℕ := (M.map fun i : Fin p => p ^ i.val).sum

/-- Product of the linear factors `X + i` over a multiset of indices. -/
noncomputable def P (p : ℕ) (M : Multiset (Fin p)) : (ZMod p)[X] :=
  (M.map fun i : Fin p => X + C (i.val : ZMod p)).prod

lemma E_add (M N : Multiset (Fin p)) : E p (M + N) = E p M + E p N := by
  simp [E, Multiset.map_add, Multiset.sum_add]

lemma P_monic (M : Multiset (Fin p)) : (P p M).Monic := by
  unfold P
  apply monic_multiset_prod_of_monic
  intro i _
  exact monic_X_add_C _

lemma P_natDegree (M : Multiset (Fin p)) : (P p M).natDegree = Multiset.card M := by
  unfold P
  have h1 : ∀ x : Fin p, (X + C (x.val : ZMod p)).natDegree = 1 := fun x => natDegree_X_add_C _
  rw [natDegree_multiset_prod_of_monic, Multiset.map_map]
  · rw [show (natDegree ∘ fun i : Fin p => X + C (i.val : ZMod p)) = fun _ => 1 from funext h1]
    simp
  · intro g hg
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hg
    exact monic_X_add_C _

lemma P_inj {M N : Multiset (Fin p)} (h : P p M = P p N) : M = N := by
  let g : Fin p → ZMod p := fun i => -(i.val : ZMod p)
  have hg : Function.Injective g := by
    intro a b hab
    have h1 : (a.val : ZMod p) = (b.val : ZMod p) := neg_inj.mp hab
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at h2
    exact Fin.ext h2
  have key : ∀ L : Multiset (Fin p), P p L = ((L.map g).map fun a => X - C a).prod := by
    intro L
    simp [P, g, Multiset.map_map, Function.comp_def, sub_eq_add_neg]
  have r := congrArg Polynomial.roots h
  rw [key, key, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at r
  exact Multiset.map_injective hg r

/-- Frobenius orbit of the Artin–Schreier root in characteristic `p`. -/
lemma frob {K : Type*} [CommRing K] [Algebra (ZMod p) K] [CharP K p] {θ : K}
    (h : θ ^ p = θ + 1) (i : ℕ) : θ ^ (p ^ i) = θ + (i : K) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hc : ((i : K)) ^ p = (i : K) := by
      calc (i : K) ^ p = (algebraMap (ZMod p) K (i : ZMod p)) ^ p := by rw [map_natCast]
        _ = algebraMap (ZMod p) K ((i : ZMod p) ^ p) := (map_pow _ _ _).symm
        _ = algebraMap (ZMod p) K (i : ZMod p) := by rw [ZMod.pow_card]
        _ = (i : K) := map_natCast _ _
    rw [pow_succ, pow_mul, ih, add_pow_char, h, hc]
    push_cast
    ring

lemma artin_natDegree : (X ^ p - X - 1 : (ZMod p)[X]).natDegree = p := by
  have hp1 := (Fact.out : p.Prime).one_lt
  have h1 : (X ^ p - X : (ZMod p)[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp1]
  rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [h1]
  omega

lemma pow_mod_of {K : Type*} [Monoid K] {θ : K} {u : ℕ} (h : θ ^ u = 1) (n : ℕ) :
    θ ^ n = θ ^ (n % u) := by
  conv_lhs => rw [← Nat.mod_add_div n u, pow_add, pow_mul, h, one_pow, mul_one]

/-- Two monic products of degree `p` with congruent exponent sums coincide. -/
lemma sep {u : ℕ} (hu : (X ^ p - X - 1 : (ZMod p)[X]) ∣ X ^ u - 1)
    {M N : Multiset (Fin p)} (hM : Multiset.card M = p) (hN : Multiset.card N = p)
    (h : E p M ≡ E p N [MOD u]) : M = N := by
  set f : (ZMod p)[X] := X ^ p - X - 1 with hf
  have hdeg : f.natDegree = p := artin_natDegree
  have hdeg' : f.degree ≠ 0 := by
    rw [degree_eq_natDegree (fun h0 => by simp [h0] at hdeg; exact (Fact.out : p.Prime).ne_zero hdeg.symm), hdeg]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  haveI : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f hdeg'
  haveI : CharP (AdjoinRoot f) p := charP_of_injective_algebraMap' (ZMod p) p
  set θ : AdjoinRoot f := AdjoinRoot.root f
  have hθu : θ ^ u = 1 := by
    have h0 := AdjoinRoot.mk_eq_zero.mpr hu
    simp only [map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h0
    exact sub_eq_zero.mp h0
  have orbit : θ ^ p = θ + 1 := by
    have h0 : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
    simp only [hf, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h0
    linear_combination h0
  have evalP : ∀ L : Multiset (Fin p), aeval θ (P p L) = θ ^ (E p L) := by
    intro L
    induction L using Multiset.induction_on with
    | empty => simp [P, E]
    | cons a L ih =>
      have hP : P p (a ::ₘ L) = (X + C (a.val : ZMod p)) * P p L := by
        simp [P, Multiset.map_cons, Multiset.prod_cons]
      have hE : E p (a ::ₘ L) = p ^ a.val + E p L := by
        simp [E, Multiset.map_cons, Multiset.sum_cons]
      rw [hP, hE, map_mul, ih, pow_add, frob orbit]
      simp [map_natCast]
  have heq : θ ^ (E p M) = θ ^ (E p N) := by
    rw [pow_mod_of hθu (E p M), pow_mod_of hθu (E p N), h]
  have hdvd : f ∣ P p M - P p N := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, map_sub, evalP, evalP, heq, sub_self]
  by_contra hne
  have hne' : P p M - P p N ≠ 0 := fun h0 => hne (P_inj (sub_eq_zero.mp h0))
  have hle := natDegree_le_of_dvd hdvd hne'
  have hMdeg : (P p M).natDegree = p := by rw [P_natDegree, hM]
  have hNdeg : (P p N).natDegree = p := by rw [P_natDegree, hN]
  have hlt : (P p M - P p N).degree < (P p M).degree := by
    apply degree_sub_lt
    · rw [degree_eq_natDegree (P_monic M).ne_zero, degree_eq_natDegree (P_monic N).ne_zero,
        hMdeg, hNdeg]
    · exact (P_monic M).ne_zero
    · rw [(P_monic M).leadingCoeff, (P_monic N).leadingCoeff]
  have hlt' : (P p M - P p N).natDegree < p := by
    have := natDegree_lt_natDegree hne' hlt
    omega
  omega

lemma count_val (S : Finset (Fin p)) (x : Fin p) :
    Multiset.count x S.val = if x ∈ S then 1 else 0 :=
  Multiset.count_eq_of_nodup S.nodup

/-- Numerators avoid the poles, extra pole multiplicities stay on the poles. -/
lemma comb {N1 N2 B1 B2 : Multiset (Fin p)} {S1 S2 : Finset (Fin p)}
    (hN1 : ∀ x ∈ N1, x ∉ S1) (hN2 : ∀ x ∈ N2, x ∉ S2)
    (hB1 : ∀ x ∈ B1, x ∈ S1) (hB2 : ∀ x ∈ B2, x ∈ S2)
    (h : N1 + (S2.val + B2) = N2 + (S1.val + B1)) :
    S1 = S2 ∧ N1 = N2 ∧ B1 = B2 := by
  have hc : ∀ x, Multiset.count x N1 + ((if x ∈ S2 then 1 else 0) + Multiset.count x B2) =
      Multiset.count x N2 + ((if x ∈ S1 then 1 else 0) + Multiset.count x B1) := by
    intro x
    have := congrArg (Multiset.count x) h
    simpa only [Multiset.count_add, count_val] using this
  have zN1 : ∀ x ∈ S1, Multiset.count x N1 = 0 := fun x hx =>
    Multiset.count_eq_zero.mpr (fun hm => hN1 x hm hx)
  have zN2 : ∀ x ∈ S2, Multiset.count x N2 = 0 := fun x hx =>
    Multiset.count_eq_zero.mpr (fun hm => hN2 x hm hx)
  have zB1 : ∀ x ∉ S1, Multiset.count x B1 = 0 := fun x hx =>
    Multiset.count_eq_zero.mpr (fun hm => hx (hB1 x hm))
  have zB2 : ∀ x ∉ S2, Multiset.count x B2 = 0 := fun x hx =>
    Multiset.count_eq_zero.mpr (fun hm => hx (hB2 x hm))
  have hS : S1 = S2 := by
    ext x
    constructor
    · intro hx1
      by_contra hx2
      have := hc x
      rw [zN1 x hx1, zB2 x hx2, if_neg hx2, if_pos hx1] at this
      omega
    · intro hx2
      by_contra hx1
      have := hc x
      rw [zN2 x hx2, zB1 x hx1, if_neg hx1, if_pos hx2] at this
      omega
  subst hS
  refine ⟨rfl, ?_, ?_⟩
  · ext x
    by_cases hx : x ∈ S1
    · rw [zN1 x hx, zN2 x hx]
    · have := hc x
      rw [zB1 x hx, zB2 x hx] at this
      omega
  · ext x
    by_cases hx : x ∈ S1
    · have := hc x
      rw [zN1 x hx, zN2 x hx] at this
      omega
    · rw [zB1 x hx, zB2 x hx]

/-- Normalized ratios: `s` distinct poles `S`, a numerator of degree `p-j` off the poles
and `j-s` extra pole multiplicities. -/
abbrev Dom (p j : ℕ) :=
  Σ s : Fin (j + 1), Σ S : {S : Finset (Fin p) // S.card = s.val},
    Sym {x // x ∉ S.1} (p - j) × Sym {x // x ∈ S.1} (j - s.val)

def num {j : ℕ} (d : Dom p j) : Multiset (Fin p) :=
  (d.2.2.1 : Multiset {x // x ∉ d.2.1.1}).map Subtype.val

def den {j : ℕ} (d : Dom p j) : Multiset (Fin p) :=
  d.2.1.1.val + (d.2.2.2 : Multiset {x // x ∈ d.2.1.1}).map Subtype.val

lemma card_num {j : ℕ} (d : Dom p j) : Multiset.card (num d) = p - j := by
  simp [num]

lemma card_den {j : ℕ} (d : Dom p j) : Multiset.card (den d) = j := by
  have h1 : d.2.1.1.card = d.1.val := d.2.1.2
  have h2 := d.1.isLt
  simp only [den, Multiset.card_add, Multiset.card_map, Sym.card_coe, Finset.card_val, h1]
  omega

lemma card_Dom (j : ℕ) :
    Fintype.card (Dom p j) = ∑ s : Fin (j+1), p.choose s.val *
      ((p - s.val).multichoose (p - j) * s.val.multichoose (j - s.val)) := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.card_sigma]
  have hfib : ∀ S : {S : Finset (Fin p) // S.card = s.val},
      Fintype.card (Sym {x // x ∉ S.1} (p - j) × Sym {x // x ∈ S.1} (j - s.val)) =
        (p - s.val).multichoose (p - j) * s.val.multichoose (j - s.val) := by
    intro S
    rw [Fintype.card_prod, Sym.card_sym_eq_multichoose, Sym.card_sym_eq_multichoose,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, S.2]
  rw [Finset.sum_congr rfl (fun S _ => hfib S), Finset.sum_const, Finset.card_univ,
    Fintype.card_finset_len, Fintype.card_fin, smul_eq_mul]

end OMA.P_mo_491716_R1_H1_R2_H1

open OMA.P_mo_491716_R1_H1_R2_H1 in
theorem OMA.solution : OMA.R_mo_491716_R1_H1_R2.H1 := by
  unfold OMA.R_mo_491716_R1_H1_R2.H1
  intro p u hp hu hdiv j hj
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero u := ⟨hu.ne'⟩
  rw [← card_Dom]
  let Φ : Dom p j → ZMod u := fun d => (E p (num d) : ZMod u) - (E p (den d) : ZMod u)
  have hΦ : Function.Injective Φ := by
    rintro ⟨s1, ⟨S1, hS1⟩, A1, B1⟩ ⟨s2, ⟨S2, hS2⟩, A2, B2⟩ h
    have h' : ((E p (num ⟨s1, ⟨S1, hS1⟩, A1, B1⟩) + E p (den ⟨s2, ⟨S2, hS2⟩, A2, B2⟩) : ℕ) : ZMod u) =
        ((E p (num ⟨s2, ⟨S2, hS2⟩, A2, B2⟩) + E p (den ⟨s1, ⟨S1, hS1⟩, A1, B1⟩) : ℕ) : ZMod u) := by
      push_cast
      simp only [Φ] at h
      linear_combination h
    rw [ZMod.natCast_eq_natCast_iff, ← E_add, ← E_add] at h'
    have hsum := sep hdiv (by rw [Multiset.card_add, card_num, card_den]; omega)
      (by rw [Multiset.card_add, card_num, card_den]; omega) h'
    obtain ⟨hS, hN, hB⟩ := comb (N1 := num ⟨s1, ⟨S1, hS1⟩, A1, B1⟩)
      (N2 := num ⟨s2, ⟨S2, hS2⟩, A2, B2⟩)
      (B1 := (B1 : Multiset {x // x ∈ S1}).map Subtype.val)
      (B2 := (B2 : Multiset {x // x ∈ S2}).map Subtype.val)
      (by intro x hx; obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact y.2)
      (by intro x hx; obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact y.2)
      (by intro x hx; obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact y.2)
      (by intro x hx; obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact y.2)
      hsum
    subst hS
    have hs : s1 = s2 := Fin.ext (hS1.symm.trans hS2)
    subst hs
    have hA : A1 = A2 := Sym.coe_injective (Multiset.map_injective Subtype.val_injective hN)
    have hB' : B1 = B2 := Sym.coe_injective (Multiset.map_injective Subtype.val_injective hB)
    subst hA
    subst hB'
    rfl
  calc Fintype.card (Dom p j) ≤ Fintype.card (ZMod u) := Fintype.card_le_of_injective Φ hΦ
    _ = u := ZMod.card u

