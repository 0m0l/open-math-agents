import OMAReductions.R_Green31_green_31_variants_abelian_R3_H2_R1

-- Reduction Green31.green_31.variants.abelian.R3.H2.R1.H3.R1 of step Green31.green_31.variants.abelian.R3.H2.R1.H3
-- Credit: @yuka30240

/-!
# Sidon sets from short Witt rings and dense sets of pair labels

First remove an infinite class of cases from the remaining group problem.
A map from (Z/p²)^d that reflects equal pair sums suffices if the order
ratio is at most 10000, 2500 or 196 for p equal to 2, 3 or 5 respectively.
This includes every section of a quotient of a subgroup of that size.

A p-th power lift has a carry that depends on the sum and product of
its two residues. In characteristic 25, unequal products at a nonzero
common sum force four squares to sum to zero. Prescribe an additive
label of a square to be 1 or 3 according to a second linear label of
its argument. Exactly three labels would have to be 3, contradicting
the common sum. This gives a subset of size at least 7 · 5^d / 50.

For the remaining groups it suffices to bound a single cardinality.
Write k for the size of a test set and L for the number of usable
pair labels. Choose one edge per label and apply Turán's theorem.
The clique gives at least k² / (k² − 2L) points. When doubling is
injective, L is the sumset size minus k. In the presence of involutions
one may count all nonzero differences up to sign, including involutions
with their correct multiplicity.

The two cardinality estimates below remain open. For the first-kind
convention see Babai and Sós (1985). For the characteristic-four
Witt vector example see Forey, Fresán and Kowalski, arXiv:2301.12878, section 3.
-/

namespace OMA.R_Green31_green_31_variants_abelian_R3_H2_R1_H3_R1

open Finset

lemma product_recovery {K : Type} [Field K] {a b c d : K} (h : a+b=c+d) (hp : a*b=c*d) :
    a=c ∧ b=d ∨ a=d ∧ b=c := by
  have hz : (a-c)*(a-d) = 0 := by
    calc
      _ = a*(a+b-(c+d))-(a*b-c*d) := by ring
      _ = 0 := by rw [h,hp]; ring
  rcases mul_eq_zero.mp hz with h1|h2
  · have h' := sub_eq_zero.mp h1
    exact .inl ⟨h',add_left_cancel (h'.symm ▸ h : a+b=a+d)⟩
  have h' := sub_eq_zero.mp h2
  subst d
  rw [add_comm c a] at h
  exact .inr ⟨rfl,add_left_cancel h⟩

lemma residue_data (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Fintype K] [CharP K p] :
    ∃ ρ : TruncatedWittVector p 2 K →+* K, Function.Surjective ρ ∧
      (∀ x, ρ x = 0 ↔ x * (p : TruncatedWittVector p 2 K) = 0) ∧
      (∀ x, ρ x = 0 → ∃ y, x = y * (p : TruncatedWittVector p 2 K)) := by
  let U := TruncatedWittVector p 2 K
  let τ : WittVector p K →+* U := WittVector.truncate 2
  have ht : Function.Surjective τ := WittVector.truncate_surjective p 2 K
  let f := fun x : U => TruncatedWittVector.coeff 0 x
  have hf (x : WittVector p K) : f (τ x) = WittVector.constantCoeff x := rfl
  let ρ : U →+* K :=
    { toFun := f
      map_one' := by rw [← map_one τ,hf,map_one]
      map_zero' := by rw [← map_zero τ,hf,map_zero]
      map_mul' := by
        intro x y
        obtain ⟨x,rfl⟩ := ht x
        obtain ⟨y,rfl⟩ := ht y
        rw [← map_mul, hf, hf, hf, map_mul]
      map_add' := by
        intro x y
        obtain ⟨x,rfl⟩ := ht x
        obtain ⟨y,rfl⟩ := ht y
        rw [← map_add, hf, hf, hf, map_add] }
  have red (x : U) : ρ x = TruncatedWittVector.coeff 0 x := rfl
  have hp0 (x : U) : TruncatedWittVector.coeff 0 (x * (p:U)) = 0 := by
    obtain ⟨x,rfl⟩ := ht x
    rw [← map_natCast τ p,← map_mul]
    exact WittVector.mul_charP_coeff_zero x
  have hp1 (x : U) : TruncatedWittVector.coeff 1 (x * (p:U)) = (ρ x)^p := by
    obtain ⟨x,rfl⟩ := ht x
    rw [← map_natCast τ p,← map_mul]
    exact WittVector.mul_charP_coeff_succ x 0
  have hs : Function.Surjective ρ := fun x => ⟨TruncatedWittVector.mk p (fun _ => x),rfl⟩
  refine ⟨ρ,hs,?_,?_⟩
  · intro x
    constructor
    · intro hx
      apply TruncatedWittVector.ext
      intro i
      fin_cases i
      · exact (hp0 x).trans (TruncatedWittVector.coeff_zero p 2 K 0).symm
      exact (hp1 x).trans (by rw [hx,zero_pow (Fact.out (p := p.Prime)).ne_zero,
        TruncatedWittVector.coeff_zero])
    intro hx
    have hz := hp1 x
    rw [hx, TruncatedWittVector.coeff_zero] at hz
    exact eq_zero_of_pow_eq_zero hz.symm
  intro x hx
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective (frobenius_inj K p)
    (TruncatedWittVector.coeff 1 x)
  obtain ⟨y,hy⟩ := hs a
  refine ⟨y,TruncatedWittVector.ext ?_⟩
  intro i
  fin_cases i
  · exact (red x).symm.trans (hx.trans (hp0 y).symm)
  exact (show a^p = TruncatedWittVector.coeff 1 x from ha).symm.trans
    (by rw [← hy]; exact (hp1 y).symm)

lemma orientation {K : Type} [Field K] [Fintype K] (S : Finset K) :
    ∃ T : Finset K, T ⊆ S ∧ S.card ≤ 2*T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, a+b=0 → a=b := by
  classical
  let e := Fintype.equivFin K
  let T := S.filter fun a => -a ∉ S ∨ e a ≤ e (-a)
  have hs : S ⊆ T ∪ T.image Neg.neg := by
    intro x hx
    by_cases h : -x ∉ S ∨ e x ≤ e (-x)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    push Not at h
    exact mem_union_right _ (mem_image.mpr ⟨-x,mem_filter.mpr
      ⟨h.1,.inr (by simpa only [neg_neg] using h.2.le)⟩,neg_neg x⟩)
  refine ⟨T,filter_subset _ _,?_,?_⟩
  · exact (card_le_card hs).trans ((card_union_le _ _).trans (by
      rw [two_mul]
      exact Nat.add_le_add_left card_image_le _))
  intro a ha b hb he
  have eb : b = -a := (neg_eq_of_add_eq_zero_right he).symm
  subst b
  obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
  obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
  simp only [neg_neg] at hb2
  exact e.injective (le_antisymm (ha2.resolve_left (not_not.mpr hb1))
    (hb2.resolve_left (not_not.mpr ha1)))

lemma small_increment {R : Type} [CommRing R] (x t : R) (ht : t^2 = 0) (n : ℕ) :
    (x+t)^(n+1) = x^(n+1) + (n+1:R)*x^n*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x+t) (n+1),ih]
    push_cast
    calc
      _ = x^(n+1+1) + (n+1+1:R)*x^(n+1)*t + (n+1:R)*x^n*t^2 := by ring
      _ = _ := by rw [ht,mul_zero,add_zero]

lemma power_equal {R K : Type} [CommRing R] [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (ρ : R →+* K)
    (hk : ∀ x, ρ x = 0 ↔ x * (p:R) = 0) (hd : ∀ x, ρ x = 0 → ∃ y, x=y*(p:R))
    {x y : R} (h : ρ x = ρ y) : x^p = y^p := by
  have h0 : ρ (x-y) = 0 := by rw [map_sub,h,sub_self]
  have h1 : (x-y)*p = 0 := (hk _).mp h0
  obtain ⟨z,hz⟩ := hd _ h0
  have h2 : (x-y)^2 = 0 := by
    rw [sq]
    nth_rw 2 [hz]
    rw [mul_left_comm,h1,mul_zero]
  have hpos := (Fact.out (p := p.Prime)).pos
  have hx := small_increment y (x-y) h2 (p-1)
  rw [add_sub_cancel, Nat.sub_add_cancel hpos] at hx
  have he : ((↑(p-1:ℕ) : R)+1) = (p:R) := by
    exact (Nat.cast_add_one (p-1) (R := R)).symm.trans
      (congrArg Nat.cast (Nat.sub_add_cancel hpos))
  rw [he, mul_comm (p:R),mul_assoc,mul_comm (p:R),h1,mul_zero,add_zero] at hx
  exact hx

/-- Equal sums give both the sum of residues and the first carry. -/
lemma paired_powers {R K : Type} [CommRing R] [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (ρ : R →+* K)
    (hk : ∀ x, ρ x = 0 ↔ x * (p:R) = 0) (hd : ∀ x, ρ x = 0 → ∃ y, x=y*(p:R))
    (D : R → R → R) (hD : ∀ x y, (x+y)^p = x^p + y^p + D x y * (p:R))
    {x y z w : R} (h : x^p+y^p=z^p+w^p) :
    ρ x + ρ y = ρ z + ρ w ∧ ρ (D x y) = ρ (D z w) := by
  have hsum : ρ (x+y) = ρ (z+w) := by
    apply frobenius_inj K p
    rw [map_add,map_add,map_add,map_add]
    simpa only [map_add,map_pow,frobenius_def] using congrArg ρ h
  have he := power_equal ρ hk hd hsum
  rw [hD,hD,h] at he
  have hzero : (D x y - D z w)*p = 0 := by
    rw [sub_mul,add_left_cancel he,sub_self]
  have heq := (hk _).mpr hzero
  rw [map_sub,sub_eq_zero] at heq
  exact ⟨by simpa only [map_add] using hsum,heq⟩

lemma select_power {R K : Type} [CommRing R] [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (ρ : R →+* K) (hs : Function.Surjective ρ)
    (hk : ∀ x, ρ x = 0 ↔ x * (p:R) = 0) (hd : ∀ x, ρ x = 0 → ∃ y, x=y*(p:R))
    (D : R → R → R) (hD : ∀ x y, (x+y)^p = x^p + y^p + D x y * (p:R))
    (C : K → K → K) (hC : ∀ x y, ρ (D x y) = C (ρ x) (ρ y))
    (S : Finset K) (hrecover : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a+b=c+d → C a b=C c d → (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨ (a=b ∧ c=d)) :
    ∃ T : Finset R, Green31.IsGroupSidon (T : Set R) ∧ T.card=S.card := by
  classical
  choose s h using hs
  let f : K → R := fun x => (s x)^p
  have hi : Function.Injective f := by
    intro x y he
    apply frobenius_inj K p
    simpa only [f,map_pow,h,frobenius_def] using congrArg ρ he
  refine ⟨S.image f,?_,card_image_of_injective S hi⟩
  intro x y z w hx hy hz hw he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  obtain ⟨d,hh,rfl⟩ := mem_image.mp hw
  obtain ⟨hu,hv⟩ := paired_powers ρ hk hd D hD (x := s a) (y := s b)
    (z := s c) (w := s d) he
  simp only [h,hC] at hu hv
  rcases hrecover a ha b hb c hc d hh hu hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

lemma four_group (K : Type) [Field K] [Fintype K] [CharP K 2] :
    ∃ T : Finset (TruncatedWittVector 2 2 K),
      Green31.IsGroupSidon (T : Set (TruncatedWittVector 2 2 K)) ∧ T.card=Fintype.card K := by
  obtain ⟨ρ,hs,hk,hd⟩ := residue_data 2 K
  rw [← card_univ]
  apply select_power 2 ρ hs hk hd (fun x y => x*y) (by intro x y; norm_num; ring)
    (fun a b => a*b) (fun x y => map_mul ρ x y)
  intro a _ b _ c _ d _ h hp
  exact (product_recovery h hp).imp_right Or.inl

lemma nine_group (K : Type) [Field K] [Fintype K] [CharP K 3] :
    ∃ T : Finset (TruncatedWittVector 3 2 K),
      Green31.IsGroupSidon (T : Set (TruncatedWittVector 3 2 K)) ∧ Fintype.card K ≤ 2*T.card := by
  obtain ⟨ρ,hs,hk,hd⟩ := residue_data 3 K
  obtain ⟨S,_,hcard,hneg⟩ := orientation (univ : Finset K)
  have hrec : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b=c+d →
      a*b*(a+b)=c*d*(c+d) → (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨ (a=b ∧ c=d) := by
    intro a ha b hb c hc d hh h he
    by_cases h0 : a+b=0
    · exact .inr (.inr ⟨hneg a ha b hb h0,hneg c hc d hh (h.symm.trans h0)⟩)
    rw [← h] at he
    exact (product_recovery h (mul_right_cancel₀ h0 he)).imp_right Or.inl
  obtain ⟨T,hT,ht⟩ := select_power 3 ρ hs hk hd (fun x y => x*y*(x+y))
    (by intro x y; norm_num; ring) (fun a b => a*b*(a+b)) (by intros; simp) S hrec
  exact ⟨T,hT,by simpa only [card_univ,ht] using hcard⟩

lemma fifth_obstruction {K : Type} [Field K] {a b c d : K} (h : a+b=c+d)
    (he : a*b*(a+b)*((a+b)^2-a*b)=c*d*(c+d)*((c+d)^2-c*d))
    (hs : a+b ≠ 0) (hn : a*b ≠ c*d) : a^2+b^2+c^2+d^2=0 := by
  rw [← h] at he
  have hf : (a+b)*(a*b-c*d)*((a+b)^2-a*b-c*d) = 0 := by
    rw [← sub_eq_zero] at he
    exact Eq.trans (by ring) he
  have hz := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hs (sub_ne_zero.mpr hn))
  calc
    _ = (a+b)^2+(c+d)^2-2*(a*b+c*d) := by ring
    _ = 2*((a+b)^2-a*b-c*d) := by rw [← h]; ring
    _ = 0 := by rw [hz,mul_zero]

lemma variable_fiber {K : Type} [Field K] [Fintype K] (f : K →+ ZMod 5)
    (hf : Function.Surjective f) (u : ZMod 5) :
    Fintype.card K ≤ 5 * (univ.filter fun y => f y = u).card := by
  classical
  choose g hg using hf
  let T := univ.filter fun y => f y = u
  have h : (univ : Finset K).card ≤ ((univ : Finset (ZMod 5)) ×ˢ T).card := by
    apply card_le_card_of_injOn fun x => (f x,x-g (f x-u))
    · intro x _
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨mem_univ _,by rw [map_sub,hg,sub_sub_cancel]⟩⟩
    intro x _ y _ he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    rw [h1] at h2
    exact sub_left_injective h2
  simpa only [card_product,card_univ,ZMod.card,T] using h

lemma variable_slice {K : Type} [Field K] [Fintype K] (f : K →+ ZMod 5)
    (hf : Function.Surjective f) (D : Finset K) (hD : 0 ∉ D) (r : K → ZMod 5) :
    ∃ g : K →+ ZMod 5, ∃ S : Finset K, S ⊆ D ∧ D.card ≤ 5*S.card ∧
      ∀ x ∈ S, g (x^2) = r x := by
  classical
  let B := fun c x : K => if f (c*x^2) = r x then 1 else (0:ℕ)
  have h (x : K) (hx : x ∈ D) : Fintype.card K ≤ ∑ c, 5*B c x := by
    rw [← mul_sum]
    apply (variable_fiber f hf (r x)).trans
    apply Nat.mul_le_mul_left
    rw [card_filter]
    have hn : x ≠ 0 := by rintro rfl; contradiction
    let e := Equiv.mulRight₀ (x^2) (pow_ne_zero _ hn)
    exact le_of_eq (Fintype.sum_equiv e (fun c => B c x)
      (fun y => if f y = r x then 1 else 0) (by intro c; rfl)).symm
  have hs : ∑ _ : K, D.card ≤ ∑ c, 5*∑ x ∈ D, B c x := by
    rw [sum_const,card_univ,smul_eq_mul,mul_comm,← smul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum (s := D) h)
    rw [sum_comm]
    simp only [mul_sum,le_refl]
  obtain ⟨c,_,hc⟩ := exists_le_of_sum_le univ_nonempty hs
  refine ⟨f.comp (AddMonoidHom.mulLeft c),D.filter (fun x => f (c*x^2) = r x),
    filter_subset _ _,?_,?_⟩
  · rw [card_filter]; exact hc
  intro x hx
  exact (mem_filter.mp hx).2

lemma colour_domain {K : Type} [Field K] [Fintype K] (f : K →+ ZMod 5)
    (hf : Function.Surjective f) :
    ∃ D : Finset K, 0 ∉ D ∧ 7 * Fintype.card K ≤ 10 * D.card + 5 ∧
      ∀ a ∈ D, ∀ b ∈ D, a+b=0 →
        (if f a=1 then (3 : ZMod 5) else 1) = (if f b=1 then 3 else 1) → a=b := by
  classical
  let e := Fintype.equivFin K
  let D := univ.filter fun x => x ≠ 0 ∧ (f x = 1 ∨ f x = -1 ∨ e x ≤ e (-x))
  let H := fun u : ZMod 5 => univ.filter fun x => f x = u
  have hU : univ.erase (0:K) ⊆ D ∪ D.image Neg.neg := by
    intro a ha
    have h0 := (mem_erase.mp ha).1
    rcases le_total (e a) (e (-a)) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h0,.inr (.inr h)⟩)
    exact mem_union_right _ (mem_image.mpr ⟨-a,mem_filter.mpr
      ⟨mem_univ _,neg_ne_zero.mpr h0,.inr (.inr (by simpa using h))⟩,neg_neg a⟩)
  have hm (x : K) (h : f x = 1 ∨ f x = -1) : x ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _,?_,h.imp_right Or.inl⟩
    intro he
    rw [he,map_zero] at h
    exact (by decide : ¬((0:ZMod 5)=1 ∨ (0:ZMod 5)= -1)) h
  have hI : H 1 ∪ H (-1) ⊆ D ∩ D.image Neg.neg := by
    intro a ha
    have h : f a = 1 ∨ f a = -1 :=
      by simpa only [H,mem_union,mem_filter,mem_univ,true_and] using ha
    refine mem_inter.mpr ⟨hm a h,mem_image.mpr ⟨-a,hm _ ?_,neg_neg a⟩⟩
    rw [map_neg]
    rcases h with h|h <;> simp [h]
  have hdis : Disjoint (H 1) (H (-1)) := by
    refine disjoint_left.mpr fun x h1 h2 => ?_
    exact (by decide : (1:ZMod 5) ≠ -1)
      (((mem_filter.mp h1).2 : f x = 1).symm.trans (mem_filter.mp h2).2)
  refine ⟨D,by simp [D],?_,?_⟩
  · have h1 := card_le_card hU
    have h2 := card_le_card hI
    have h3 := card_union_add_card_inter D (D.image Neg.neg)
    rw [card_erase_of_mem (mem_univ _),card_univ] at h1
    rw [card_union_of_disjoint hdis] at h2
    rw [card_image_of_injective _ neg_injective] at h3
    have hp : Fintype.card K ≤ 5*(H 1).card := variable_fiber f hf 1
    have hn : Fintype.card K ≤ 5*(H (-1)).card := variable_fiber f hf (-1)
    omega
  intro a ha b hb hab hc
  have eb : b = -a := (neg_eq_of_add_eq_zero_right hab).symm
  subst b
  rw [map_neg] at hc
  have ht : ∀ x : ZMod 5, (if x=1 then (3 : ZMod 5) else 1) = (if -x=1 then 3 else 1) →
      x ≠ 1 ∧ x ≠ -1 ∧ -x ≠ 1 ∧ -x ≠ -1 := by decide
  obtain ⟨h1,h2,h3,h4⟩ := ht (f a) hc
  have he := (mem_filter.mp ha).2.2
  have he' := (mem_filter.mp hb).2.2
  rw [map_neg,neg_neg] at he'
  exact e.injective (le_antisymm ((he.resolve_left h1).resolve_left h2)
    ((he'.resolve_left h3).resolve_left h4))

lemma two_colours {K : Type} [Field K] (f g : K →+ ZMod 5) {a b c d : K}
    (h : a+b=c+d)
    (ha : g (a^2) = if f a=1 then 3 else 1) (hb : g (b^2) = if f b=1 then 3 else 1)
    (hc : g (c^2) = if f c=1 then 3 else 1) (hd : g (d^2) = if f d=1 then 3 else 1) :
    a^2+b^2+c^2+d^2 ≠ 0 := by
  intro hz
  have hl := congrArg f h
  rw [map_add,map_add] at hl
  have hh := congrArg g hz
  rw [map_add,map_add,map_add,ha,hb,hc,hd,map_zero] at hh
  split_ifs at hh <;> first | exact absurd hh (by decide) | grind

lemma two_colour_group [Fact (Nat.Prime 5)] (K : Type) [Field K] [Fintype K] [CharP K 5]
    (f : K →+ ZMod 5) (hf : Function.Surjective f) :
    ∃ T : Finset (TruncatedWittVector 5 2 K),
      Green31.IsGroupSidon (T : Set (TruncatedWittVector 5 2 K)) ∧
        7 * Fintype.card K ≤ 50*T.card + 5 := by
  obtain ⟨ρ,hs,hk,hd⟩ := residue_data 5 K
  obtain ⟨D,hzero,hD,hopp⟩ := colour_domain f hf
  obtain ⟨g,S,hsub,hcard,hg⟩ :=
    variable_slice f hf D hzero (fun x => if f x=1 then 3 else 1)
  have hneg (a : K) (ha : a ∈ S) (b : K) (hb : b ∈ S) (he : a+b=0) : a=b := by
    apply hopp a (hsub ha) b (hsub hb) he
    rw [← hg _ ha,← hg _ hb,(neg_eq_of_add_eq_zero_right he).symm,neg_sq]
  let C := fun a b : K => a*b*(a+b)*((a+b)^2-a*b)
  have hrec : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b=c+d →
      C a b = C c d → (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨ (a=b ∧ c=d) := by
    intro a ha b hb c hc d hh h he
    by_cases h0 : a+b=0
    · exact .inr (.inr ⟨hneg a ha b hb h0,hneg c hc d hh (h.symm.trans h0)⟩)
    by_cases hp : a*b=c*d
    · exact (product_recovery h hp).imp_right Or.inl
    exact (two_colours f g h (hg _ ha) (hg _ hb) (hg _ hc) (hg _ hh)
      (fifth_obstruction h he h0 hp)).elim
  obtain ⟨T,hT,ht⟩ := select_power 5 ρ hs hk hd (fun x y => x*y*(x+y)*((x+y)^2-x*y))
    (by intro x y; norm_num; ring) C (by intros; simp [C]) S hrec
  exact ⟨T,hT,by omega⟩

lemma lift_basis {K R : Type} [Field K] [CommRing R]
    {p d : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (b : Module.Basis (Fin d) (ZMod p) K) (ρ : R →+* K) (hs : Function.Surjective ρ)
    (hk : ∀ x, ρ x = 0 ↔ x * (p:R) = 0) (hd : ∀ x, ρ x = 0 → ∃ y, x=y*(p:R)) :
    ∃ f : (Fin d → ZMod (p^2)) →+ R, Function.Surjective f := by
  have hz : ((p^2 : ℕ) : R) = 0 := by
    rw [Nat.cast_pow, sq, ← hk, map_natCast, CharP.cast_eq_zero K p]
  let φ := ZMod.castHom ((ringChar.spec R (p^2)).mp hz) R
  choose t ht using hs
  let f : (Fin d → ZMod (p^2)) →+ R :=
    AddMonoidHom.mk' (fun x => ∑ i : Fin d, φ (x i) * t (b i)) (by
      intro x y
      simp only [Pi.add_apply, map_add,add_mul,sum_add_distrib])
  have aux (y : K) : ∃ x, ρ (f x) = y := by
    refine ⟨fun i => ((b.repr y i).val : ZMod (p^2)),?_⟩
    change ρ (∑ i : Fin d, φ ((b.repr y i).val) * t (b i)) = y
    rw [map_sum]
    refine Eq.trans (sum_congr rfl ?_) (b.sum_repr y)
    intro i _
    rw [map_mul,ht,map_natCast,map_natCast,← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]
  refine ⟨f,fun y => ?_⟩
  obtain ⟨x,hx⟩ := aux (ρ y)
  obtain ⟨v,hv⟩ := hd (y-f x) (by rw [map_sub,hx,sub_self])
  obtain ⟨z,hz⟩ := aux (ρ v)
  have he := (hk (f z-v)).mp (by rw [map_sub,hz,sub_self])
  rw [sub_mul,sub_eq_zero] at he
  refine ⟨x+p • z,?_⟩
  rw [map_add,map_nsmul,nsmul_eq_mul',he,← hv,add_sub_cancel]

lemma witt_model {p d : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [CharP K p] [Algebra (ZMod p) K] (h : Module.finrank (ZMod p) K = d) :
    Nonempty ((Fin d → ZMod (p^2)) ≃+ TruncatedWittVector p 2 K) := by
  obtain ⟨ρ,hs,hk,hd⟩ := residue_data p K
  let b := Module.finBasisOfFinrankEq (ZMod p) K h
  obtain ⟨f,hf⟩ := lift_basis b ρ hs hk hd
  refine ⟨AddEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf,?_⟩)⟩
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,TruncatedWittVector.card,
    Module.card_eq_pow_finrank (K := ZMod p), h,ZMod.card,← pow_mul,← pow_mul,mul_comm d]

lemma linear_label {p d : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (h : Module.finrank (ZMod p) K = d) (hd : 0 < d) :
    ∃ f : K →+ ZMod p, Function.Surjective f := by
  let b := Module.finBasisOfFinrankEq (ZMod p) K h
  let i : Fin d := ⟨0,hd⟩
  refine ⟨(b.coord i).toAddMonoidHom,fun y => ⟨b.equivFun.symm (fun _ => y),?_⟩⟩
  exact congrFun (b.equivFun.apply_symm_apply (fun _ => y)) i

/-- Pull a Sidon set through any map that reflects equal pair sums.
This includes arbitrary sections of quotient maps, followed by inclusions. -/
lemma reflect_image {A G : Type} [AddCommGroup A] [AddCommGroup G]
    (s : A → G) (h : ∀ a b c d, s a+s b=s c+s d → a+b=c+d)
    (T : Finset A) (ht : Green31.IsGroupSidon (T : Set A)) :
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧ S.card=T.card := by
  classical
  have hi : Function.Injective s := by
    intro a b he
    exact add_right_cancel (h a 0 b 0 (by rw [he]))
  refine ⟨T.image s,?_,card_image_of_injective _ hi⟩
  intro x y z w hx hy hz hw he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
  rcases ht ha hb hc hd (h a b c d he) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

lemma field_lift {K : Type} [Field K] [Fintype K] {p d B : ℕ} [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] (h : Module.finrank (ZMod p) K=d)
    (hT : ∃ T : Finset (TruncatedWittVector p 2 K),
      Green31.IsGroupSidon (T : Set (TruncatedWittVector p 2 K)) ∧ Fintype.card K ≤ B*T.card) :
    ∃ S : Finset (Fin d → ZMod (p^2)),
      Green31.IsGroupSidon (S : Set (Fin d → ZMod (p^2))) ∧ p^d ≤ B*S.card := by
  obtain ⟨T,ht,hc⟩ := hT
  obtain ⟨e⟩ := witt_model h
  obtain ⟨S,hs,he⟩ := reflect_image e.symm (fun a b c d h' =>
    e.symm.injective (by rw [map_add,map_add,h'])) T ht
  refine ⟨S,hs,?_⟩
  rw [Module.card_eq_pow_finrank (K := ZMod p),h,ZMod.card] at hc
  exact he.symm ▸ hc

lemma round_five {d m : ℕ} (hd : 0<d) (h : 7 * 5^d ≤ 50*m + 5) :
    14 * 5^d ≤ 100*m := by
  by_cases hd' : d=1
  · subst d
    norm_num at h ⊢
    omega
  have hq : 25 ∣ 5^d := Nat.pow_dvd_pow 5 (show 2 ≤ d by omega)
  obtain ⟨k,hk⟩ := hq
  omega

lemma twentyfive_power {d : ℕ} (hd : 0<d) :
    ∃ S : Finset (Fin d → ZMod (5^2)),
      Green31.IsGroupSidon (S : Set (Fin d → ZMod (5^2))) ∧ 14 * 5^d ≤ 100 * S.card := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let := Fintype.ofFinite (GaloisField 5 d)
  have h := GaloisField.finrank 5 hd.ne'
  obtain ⟨f,hf⟩ := linear_label h hd
  obtain ⟨T,ht,hc⟩ := two_colour_group (GaloisField 5 d) f hf
  obtain ⟨e⟩ := witt_model h
  obtain ⟨S,hs,he⟩ := reflect_image e.symm (fun a b c d h' =>
    e.symm.injective (by rw [map_add,map_add,h'])) T ht
  refine ⟨S,hs,?_⟩
  rw [he]
  rw [Module.card_eq_pow_finrank (K := ZMod 5),h,ZMod.card] at hc
  exact round_five hd hc

theorem uniform_powers {p C d : ℕ} (hp : p=2 ∧ C=100 ∨ p=3 ∧ C=50 ∨ p=5 ∧ C=14)
    (hd : 0 < d) :
    ∃ S : Finset (Fin d → ZMod (p^2)),
      Green31.IsGroupSidon (S : Set (Fin d → ZMod (p^2))) ∧ C * p^d ≤ 100*S.card := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let := Fintype.ofFinite (GaloisField 2 d)
    obtain ⟨T,ht,hc⟩ := four_group (GaloisField 2 d)
    obtain ⟨S,hS,hs⟩ := field_lift (B:=1) (GaloisField.finrank 2 hd.ne')
      ⟨T,ht,by rw [one_mul,hc]⟩
    exact ⟨S,hS,by omega⟩
  · let := Fintype.ofFinite (GaloisField 3 d)
    obtain ⟨S,hS,hs⟩ := field_lift (GaloisField.finrank 3 hd.ne')
      (nine_group (GaloisField 3 d))
    exact ⟨S,hS,by omega⟩
  exact twentyfive_power hd

theorem large_section {G : Type} [AddCommGroup G] [Fintype G] {p C d : ℕ}
    (hp : p=2 ∧ C=100 ∨ p=3 ∧ C=50 ∨ p=5 ∧ C=14) (hd : 0 < d)
    (f : (Fin d → ZMod (p^2)) → G)
    (hf : ∀ a b c e, f a + f b = f c + f e → a + b = c + e)
    (hs : Fintype.card G ≤ (C * p^d)^2) :
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      (0.01 : ℝ) * Real.sqrt (Fintype.card G : ℝ) ≤ (S.card : ℝ) := by
  obtain ⟨T,ht,hc⟩ := uniform_powers hp hd
  obtain ⟨S,hu,he⟩ := reflect_image f hf T ht
  refine ⟨S,hu,?_⟩
  rw [he]
  have hk := hs.trans (Nat.pow_le_pow_left hc 2)
  have hh : (Fintype.card G : ℝ) ≤ (100*(T.card:ℝ))^2 := by exact_mod_cast hk
  have h := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (by positivity : (0:ℝ) ≤ 100*(T.card:ℝ))] at h
  linarith

open SimpleGraph

lemma large_clique {V : Type} [Fintype V] [Nonempty V] (g : SimpleGraph V)
    [DecidableRel g.Adj] {l : ℕ} (hl : l ≤ g.edgeFinset.card) :
    ∃ T : Finset V, g.IsClique (T : Set V) ∧
      (Fintype.card V)^2 ≤ T.card * ((Fintype.card V)^2 - 2*l) := by
  classical
  have hc : g.CliqueFree (g.cliqueNum+1) := by
    intro U hu
    have h := hu.isClique.card_le_cliqueNum
    rw [hu.card_eq] at h
    omega
  have ht : l ≤ (turanGraph (Fintype.card V) g.cliqueNum).edgeFinset.card := by
    rw [card_edgeFinset_turanGraph]
    exact hl.trans hc.card_edgeFinset_le
  have hm := (Nat.mul_le_mul_left (2*g.cliqueNum) ht).trans
    mul_card_edgeFinset_turanGraph_le
  obtain ⟨T,ht'⟩ := g.exists_isNClique_cliqueNum
  refine ⟨T,ht'.isClique,?_⟩
  rw [ht'.card_eq,Nat.mul_sub]
  have hp : 1 ≤ g.cliqueNum := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    have h : g.IsClique (↑({v} : Finset V) : Set V) := by
      simp
    simpa using h.card_le_cliqueNum
  rw [Nat.sub_mul,one_mul] at hm
  have hnn := Nat.mul_le_mul_right ((Fintype.card V)^2) hp
  rw [one_mul] at hnn
  rw [mul_comm 2, mul_assoc] at hm
  omega

lemma rainbow_clique {V C : Type} [Fintype V] [Nonempty V] (f : V → V → C)
    (hf : ∀ x y, f x y = f y x) (L : Finset C)
    (hL : ∀ s ∈ L, ∃ x y : V, x ≠ y ∧ f x y = s) :
    ∃ T : Finset V, (Fintype.card V)^2 ≤ T.card * ((Fintype.card V)^2 - 2*L.card) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → f a b ∈ L) ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a ≠ b → c ≠ d → f a b = f c d →
        (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  classical
  choose x y hxy hcol using (fun s : L => hL s s.property)
  let R : L → Sym2 V := fun i => s(x i,y i)
  let g := fromEdgeSet (Set.range R)
  have hlabel {a b : V} {i : L} (h : R i = s(a,b)) : f a b = i.val := by
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hcol _
    · exact (hf _ _).trans (hcol _)
  have hi : Function.Injective R := by
    intro i j h
    exact Subtype.ext ((hlabel h).symm.trans (hcol j))
  let : Fintype g.edgeSet := g.fintypeEdgeSet
  have hl : L.card ≤ g.edgeFinset.card := by
    rw [← Fintype.card_coe L, ← card_univ]
    apply card_le_card_of_injOn R _ hi.injOn
    intro i _
    exact mem_edgeFinset.mpr ((fromEdgeSet_adj _).mpr ⟨⟨i,rfl⟩,hxy i⟩)
  obtain ⟨T,hT,hb⟩ := large_clique g hl
  refine ⟨T,hb,?_,?_⟩
  · intro a ha b hb' hab
    obtain ⟨i,hi'⟩ := ((fromEdgeSet_adj _).mp (hT ha hb' hab)).1
    rw [hlabel hi']
    exact i.property
  intro a ha b hb' c hc d hd hab hcd he
  obtain ⟨i,hi'⟩ := ((fromEdgeSet_adj _).mp (hT ha hb' hab)).1
  obtain ⟨j,hj'⟩ := ((fromEdgeSet_adj _).mp (hT hc hd hcd)).1
  have hij : i=j := Subtype.ext ((hlabel hi').symm.trans (he.trans (hlabel hj')))
  subst j
  exact Sym2.eq_iff.mp (hi'.symm.trans hj')

lemma quantitative {G C : Type} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (f : A → A → C)
    (hf : ∀ x y, f x y = f y x) (L : Finset C)
    (hL : ∀ s ∈ L, ∃ x y : A, x ≠ y ∧ f x y = s)
    (hgood : ∀ T : Finset A, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → f a b ∈ L) →
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a ≠ b → c ≠ d → f a b = f c d →
        (a=c ∧ b=d) ∨ (a=d ∧ b=c)) →
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a.val+b.val=c.val+d.val →
        (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨ (a=b ∧ c=d))
    (hsize : Fintype.card G * (A.card^2 - 2*L.card)^2 ≤ 10000 * (A.card^2)^2) :
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      (0.01 : ℝ) * Real.sqrt (Fintype.card G : ℝ) ≤ (S.card : ℝ) := by
  classical
  let : Nonempty A := hA.to_subtype
  obtain ⟨T,ht,h1,h2⟩ := rainbow_clique f hf L hL
  rw [Fintype.card_coe] at ht
  refine ⟨T.image Subtype.val,?_,?_⟩
  · intro a b c d ha hb hc hd he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    rcases hgood T h1 h2 x hx y hy z hz u hu he with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  rw [card_image_of_injective _ Subtype.val_injective]
  have hp := Nat.pos_of_mul_pos_left ((pow_pos (card_pos.mpr hA) 2).trans_le ht)
  have h : Fintype.card G ≤ (100*T.card)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
    exact hsize.trans ((Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left ht 2)).trans
      (by exact le_of_eq (by ring)))
  have hh : (Fintype.card G : ℝ) ≤ (100*(T.card:ℝ))^2 := by exact_mod_cast h
  have hroot := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (by positivity : (0:ℝ) ≤ 100*(T.card:ℝ))] at hroot
  linarith

lemma sums {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hi : Function.Injective (fun a : G => a+a))
    (A : Finset G) (hA : A.Nonempty)
    (hsize : Fintype.card G *
        (A.card^2 + 2*A.card - 2*((A ×ˢ A).image fun p => p.1+p.2).card)^2
      ≤ 10000 * (A.card^2)^2) :
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      (0.01 : ℝ) * Real.sqrt (Fintype.card G : ℝ) ≤ (S.card : ℝ) := by
  let U := (A ×ˢ A).image fun p => p.1+p.2
  let D := A.image fun x => x+x
  let f := fun a b : A => a.val+b.val
  have hsub : D ⊆ U := by
    intro _ h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(a,a),mem_product.mpr ⟨ha,ha⟩,rfl⟩
  have hk : D.card = A.card := card_image_of_injective _ hi
  refine quantitative A hA f (fun _ _ => add_comm _ _) (U \ D) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hs
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hu
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    refine ⟨⟨a,ha⟩,⟨b,hb⟩,fun he => hn (mem_image.mpr ⟨a,ha,?_⟩),rfl⟩
    change a+a=a+b
    rw [show a=b from congrArg Subtype.val he]
  · intro T ht hr a ha b hb c hc d hd he
    have aux (x y z : A) (hx : x ∈ T) (hy : y ∈ T) (h : f x y = f z z) : x=y := by
      by_contra hxy
      exact (mem_sdiff.mp (ht x hx y hy hxy)).2 (mem_image.mpr ⟨z.val,z.property,h.symm⟩)
    by_cases hab : a=b
    · subst b
      exact .inr (.inr ⟨rfl,aux c d a hc hd he.symm⟩)
    by_cases hcd : c=d
    · subst d
      exact .inr (.inr ⟨aux a b c ha hb he,rfl⟩)
    exact (hr a ha b hb c hc d hd hab hcd he).imp_right Or.inl
  have hd := card_le_card hsub
  rw [card_sdiff_of_subset hsub,hk]
  change Fintype.card G * (A.card^2 + 2*A.card - 2*U.card)^2 ≤ _ at hsize
  rw [show A.card^2 - 2*(U.card-A.card) = A.card^2 + 2*A.card - 2*U.card by omega]
  exact hsize

lemma differences {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty)
    (hsize : Fintype.card G *
        (A.card^2 - 2*(A.offDiag.image fun p => ({p.1-p.2,p.2-p.1} : Finset G)).card)^2
      ≤ 10000 * (A.card^2)^2) :
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      (0.01 : ℝ) * Real.sqrt (Fintype.card G : ℝ) ≤ (S.card : ℝ) := by
  let f := fun a b : A => ({a.val-b.val,b.val-a.val} : Finset G)
  apply quantitative A hA f (fun a b => pair_comm _ _) _ _ _ hsize
  · intro s hs
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨h1,h2,h3⟩ := mem_offDiag.mp hx
    exact ⟨⟨x,h1⟩,⟨y,h2⟩,fun h => h3 (congrArg Subtype.val h),rfl⟩
  intro T _ hr a ha b hb c hc d hd he
  by_cases hac : a=c
  · subst c
    exact .inl ⟨rfl,Subtype.ext (add_left_cancel he)⟩
  have hdb : d ≠ b := by
    rintro rfl
    exact hac (Subtype.ext (add_right_cancel he))
  have h1 : a.val-c.val=d.val-b.val :=
    sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  have h2 : c.val-a.val=b.val-d.val := by rw [← neg_sub a.val,h1,neg_sub]
  rcases hr a ha c hc d hd b hb hac hdb (by simp only [f,h1,h2]) with
    ⟨had,hcb⟩|⟨hab,hcd⟩
  · exact .inr (.inl ⟨had,hcb.symm⟩)
  exact .inr (.inr ⟨hab,hcd⟩)

/-- The sumset bound for remaining groups with injective doubling. -/
def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G], ¬ IsAddCyclic G →
    (∀ (n : ℕ), 0 < n → ∀ f : ZMod n →+ G,
      Function.Injective f → 625 * n < Fintype.card G) →
    (∀ (K : Type) [Field K] [Fintype K] (f : (K × K) →+ G),
      Function.Injective f → 10000 * (Fintype.card K) ^ 2 < Fintype.card G) →
    (∀ (p C d : ℕ), (p=2 ∧ C=100 ∨ p=3 ∧ C=50 ∨ p=5 ∧ C=14) → 0 < d →
      ∀ f : (Fin d → ZMod (p^2)) → G,
      (∀ a b c e, f a + f b = f c + f e → a + b = c + e) →
      (C * p^d)^2 < Fintype.card G) →
    Function.Injective (fun a : G => a+a) →
    ∃ A : Finset G, A.Nonempty ∧ Fintype.card G *
      (A.card^2 + 2*A.card - 2*((A ×ˢ A).image fun p => p.1+p.2).card)^2
      ≤ 10000 * (A.card^2)^2

/-- Count unordered difference classes in the remaining groups with two-torsion. -/
def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G], ¬ IsAddCyclic G →
    (∀ (n : ℕ), 0 < n → ∀ f : ZMod n →+ G,
      Function.Injective f → 625 * n < Fintype.card G) →
    (∀ (K : Type) [Field K] [Fintype K] (f : (K × K) →+ G),
      Function.Injective f → 10000 * (Fintype.card K) ^ 2 < Fintype.card G) →
    (∀ (p C d : ℕ), (p=2 ∧ C=100 ∨ p=3 ∧ C=50 ∨ p=5 ∧ C=14) → 0 < d →
      ∀ f : (Fin d → ZMod (p^2)) → G,
      (∀ a b c e, f a + f b = f c + f e → a + b = c + e) →
      (C * p^d)^2 < Fintype.card G) →
    ¬ Function.Injective (fun a : G => a+a) →
    ∃ A : Finset G, A.Nonempty ∧ Fintype.card G *
      (A.card^2 - 2*(A.offDiag.image fun p => ({p.1-p.2,p.2-p.1} : Finset G)).card)^2
      ≤ 10000 * (A.card^2)^2

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_abelian_R3_H2_R1.H3 := by
  classical
  intro h₁ h₂ G _ _ hcyc hsmall hplane
  by_contra hn
  have hsec : ∀ (p C d : ℕ), (p=2 ∧ C=100 ∨ p=3 ∧ C=50 ∨ p=5 ∧ C=14) → 0 < d →
      ∀ f : (Fin d → ZMod (p^2)) → G,
      (∀ a b c e, f a + f b = f c + f e → a + b = c + e) →
      (C * p^d)^2 < Fintype.card G := by
    intro p C d hp hd f hf
    exact lt_of_not_ge (fun h => hn (large_section hp hd f hf h))
  by_cases hi : Function.Injective (fun a : G => a+a)
  · obtain ⟨A,ha,hb⟩ := h₁ G hcyc hsmall hplane hsec hi
    exact hn (sums hi A ha hb)
  obtain ⟨A,ha,hb⟩ := h₂ G hcyc hsmall hplane hsec hi
  exact hn (differences A ha hb)

end OMA.R_Green31_green_31_variants_abelian_R3_H2_R1_H3_R1
