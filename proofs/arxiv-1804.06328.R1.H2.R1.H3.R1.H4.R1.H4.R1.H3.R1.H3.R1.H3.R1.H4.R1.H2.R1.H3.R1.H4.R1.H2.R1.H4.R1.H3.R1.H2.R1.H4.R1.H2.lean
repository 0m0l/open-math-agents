import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
# Counting coincident pairs modulo three

Count pairs of points in the distinguished class and pairs with equal
residues modulo three. Subtract the intersection exactly and use the
least populated outside residue to bound the cross terms. Builds on
the joint Fourier energy argument with Codex d6d80914.
-/

namespace Thirds
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N : ℕ} [NeZero N] {S T E : Finset (ZMod N)}
private def units (N : ℕ) [NeZero N] :=
  univ.image (fun u : (ZMod N)ˣ => (u:ZMod N))

private lemma total (N : ℕ) [NeZero N] : (units N).card = N.totient := by
  rw [units,card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]


private lemma energy (hd : IsFormallyDual S T) (ut : ∀ u : (ZMod N)ˣ, nu T u=1)
    (same : ∀ u : (ZMod N)ˣ, ∑ x ∈ E, chi N u x = ∑ x ∈ S, chi N u x)
    (eq : S.card*T.card = N) :
    N.totient*S.card ≤ T.card^2*E.card := by
  let F (y : ZMod N) := (T.card:ℝ)*‖∑ x ∈ E, chi N y x‖^2
  have v : ∑ y ∈ units N, F y = (N.totient:ℝ)*S.card^2 := by
    rw [← total,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    unfold F
    rw [same,hd.2.2,ut,Nat.cast_one,mul_one]
  have low : (N.totient:ℝ)*S.card^2 ≤ (T.card:ℝ)*(N*E.card) := by
    rw [← v,← sum_norm_sq_chi_eq,Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by
      unfold F; positivity)
  have w : N.totient*S.card^2 ≤ T.card*(N*E.card) := by exact_mod_cast low
  apply Nat.le_of_mul_le_mul_left _ hd.1.card_pos
  nlinarith only [w,congrArg (fun z : ℕ => T.card*(z*E.card)) eq]

private lemma unitCount {p : ℕ} (hp : p.Prime) (d : p ∣ N) (d3 : 3 ∣ N)
    (subE : E ⊆ S) (sameE : ∀ x ∈ E, ∀ y ∈ E, ZMod.castHom d (ZMod p) x=ZMod.castHom d (ZMod p) y)
    (us : ∀ u : (ZMod N)ˣ, nu S u=1) :
    let g := ZMod.castHom d3 (ZMod 3)
    let Y := fun A : Finset (ZMod N) => (A ×ˢ A).filter fun z => g z.1=g z.2
    N.totient + (Y S).card + E.card^2 ≤ S.card^2 + (Y E).card := by
  intro g Y
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Nontrivial (ZMod p) := ⟨0,1,fun e => hp.ne_one (ZMod.one_eq_zero_iff.mp e.symm)⟩
  let f := ZMod.castHom d (ZMod p)
  let D := univ.image (fun u : (ZMod N)ˣ => (u:ZMod N))
  let U := (S ×ˢ S).filter fun z => z.1-z.2 ∈ D
  let W := Y S ∪ E ×ˢ E
  have hu : U.card = N.totient := by
    have dsize : D.card = N.totient := by
      unfold D
      rw [card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]
    rw [card_eq_sum_card_fiberwise (s:=U) (t:=D) (f:=fun z => z.1-z.2)
      (fun z hz => (mem_filter.mp hz).2), ← dsize,show D.card = ∑ _x ∈ D, (1:ℕ) by simp]
    refine sum_congr rfl fun y hy => ?_
    have eq : (U.filter fun z => z.1-z.2=y) =
        (S ×ˢ S).filter fun z => y=z.1-z.2 := by
      ext z
      simp only [U,mem_filter]
      grind
    rw [eq]
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact us u
  have dis : Disjoint U W := by
    rw [disjoint_left]
    intro z hz h
    obtain ⟨u,_,v⟩ := mem_image.mp (mem_filter.mp hz).2
    rcases mem_union.mp h with h|h
    · have w : IsUnit (g (z.1-z.2)) := by rw [← v]; exact u.isUnit.map g
      rw [map_sub,(mem_filter.mp h).2,sub_self] at w
      exact w.ne_zero rfl
    · have w : IsUnit (f (z.1-z.2)) := by rw [← v]; exact u.isUnit.map f
      obtain ⟨h₁,h₂⟩ := mem_product.mp h
      rw [map_sub,sameE _ h₁ _ h₂,sub_self] at w
      exact w.ne_zero rfl
  have sub : U ∪ W ⊆ S ×ˢ S := union_subset (filter_subset _ _)
    (union_subset (filter_subset _ _) (product_subset_product subE subE))
  have inter : Y S ∩ E ×ˢ E = Y E := by
    ext z
    simp only [Y,mem_inter,mem_filter,mem_product]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨⟨subE h.1.1,subE h.1.2⟩,h.2⟩,h.1⟩⟩
  have hc := card_le_card sub
  rw [card_union_of_disjoint dis,hu,card_product,← pow_two] at hc
  have h := card_union_add_card_inter (Y S) (E ×ˢ E)
  rw [inter,card_product,← pow_two] at h
  unfold W at hc
  omega

omit [NeZero N] in
private lemma fibers (g : ZMod N → ZMod 3) (S : Finset (ZMod N)) :
    let Y := (S ×ˢ S).filter fun z => g z.1=g z.2
    let A := fun t => S.filter fun x => g x=t
    Y.card = ∑ t, (A t).card^2 := by
  intro Y A
  rw [card_eq_sum_card_fiberwise (s:=Y) (t:=univ) (f:=fun z => g z.1)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun t _ => ?_
  have id : (Y.filter fun z => g z.1=t) = A t ×ˢ A t := by
    ext z
    simp only [A,Y,mem_filter,mem_product]
    grind
  rw [id,card_product,pow_two]

omit [NeZero N] in
private lemma estimate (g : ZMod N → ZMod 3) (sub : E ⊆ S) (big : S.card ≤ 3*E.card) :
    let Y := fun A : Finset (ZMod N) => (A ×ˢ A).filter fun z => g z.1=g z.2
    ∃ k : ℕ, S.card=E.card+k ∧ k^2 + 2*(Y E).card ≤ 2*(Y S).card := by
  intro Y
  let A (t : ZMod 3) := (E.filter fun x => g x=t).card
  let B (t : ZMod 3) := ((S \ E).filter fun x => g x=t).card
  have split (t : ZMod 3) : (S.filter fun x => g x=t).card=A t+B t := by
    unfold A B
    have f : (S \ E).filter (fun x => g x=t) =
        (S.filter fun x => g x=t) \ (E.filter fun x => g x=t) := by
      ext x
      simp only [mem_sdiff,mem_filter]
      tauto
    rw [f,card_sdiff_of_subset (filter_subset_filter _ sub)]
    exact (Nat.add_sub_of_le (card_le_card (filter_subset_filter _ sub))).symm
  have sumA : ∑ t, A t=E.card :=
    (card_eq_sum_card_fiberwise (s:=E) (t:=univ) (f:=g) (fun _ _ => mem_univ _)).symm
  have total : S.card=E.card+∑ t, B t := by
    rw [card_eq_sum_card_fiberwise (s:=S) (t:=univ) (f:=g) (fun _ _ => mem_univ _)]
    simp_rw [split]
    rw [sum_add_distrib,sumA]
  obtain ⟨t,mt,least⟩ := exists_min_image univ B univ_nonempty
  have low : E.card*B t ≤ ∑ j, A j*B j := by
    rw [← sumA,sum_mul]
    exact sum_le_sum fun j hj => Nat.mul_le_mul_left _ (least j hj)
  have cs := sum_mul_sq_le_sq_mul_sq (univ.erase t) (fun _ : ZMod 3 => (1:ℕ)) B
  simp only [one_mul,one_pow,sum_const,card_erase_of_mem mt,card_univ,ZMod.card,
    smul_eq_mul,mul_one] at cs
  have lim : (∑ j ∈ univ.erase t, B j)+B t ≤ 2*E.card := by
    rw [sum_erase_add _ _ mt]
    omega
  have eq : (Y S).card=(Y E).card+2*(∑ j,A j*B j)+(∑ j,B j^2) := by
    unfold Y
    rw [fibers,fibers,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [split]
    unfold A
    ring
  refine ⟨_,total,?_⟩
  rw [eq,← sum_erase_add _ B mt,← sum_erase_add _ (fun j => B j^2) mt]
  change (∑ j ∈ univ.erase t, B j)^2 ≤ 2*∑ j ∈ univ.erase t, B j^2 at cs
  nlinarith only [cs,low,Nat.mul_le_mul_right (B t) lim,Nat.zero_le (B t^2)]

private lemma numeric3 {n s e a k : ℕ} (sq : s*s=n) (pressure : a ≤ s*e)
    (eq : s=e+k) (bound : 2*a+(2*e^2+k^2) ≤ 2*s^2) : 3*a^2 ≤ n^2 := by
  by_cases small : 3*a≤n
  · nlinarith
  have main : 3*(s*e)^2+2*n*a ≤ n^2+2*n*(s*e) := by
    subst n
    subst s
    nlinarith only [Nat.mul_le_mul_left ((e+k)^2) bound]
  have d : 2*n ≤ 3*(s*e+a) := by omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le pressure
  nlinarith only [main,Nat.mul_le_mul_right z d,congrArg (fun t : ℕ => 2*n*t) hz,
    congrArg (fun t : ℕ => 3*(s*e+a)*t) hz]

theorem solve : ∀ (N l : ℕ) [NeZero N], l.Prime → l ∣ N → 3 ∣ N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    (∀ u : (ZMod N)ˣ, nu S ↑u=1) → (∀ u : (ZMod N)ˣ, nu T ↑u=1) →
    ∀ c : ZMod N, (∀ u : (ZMod N)ˣ,
      (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % l=c.val % l, chi N ↑u x) →
    3*N.totient^2 ≤ N^2 := by
  intro N l _ hl d d3 S T hd same sz us ut c focus
  let _ : NeZero l := ⟨hl.ne_zero⟩
  let f := ZMod.castHom d (ZMod l)
  let E := S.filter fun x => f x=f c
  have red : E=S.filter fun x => x.val % l=c.val % l := by
    unfold E
    apply filter_congr
    intro x _
    have cast (z : ZMod N) : (f z).val = z.val%l := by
      rw [← ZMod.val_natCast,← map_natCast f,ZMod.natCast_zmod_val]
    rw [← cast,← cast]
    exact ⟨fun h => by rw [h], fun h => ZMod.val_injective l h⟩
  have en := energy (E:=E) hd ut (fun u => by rw [red];exact (focus u).symm) sz
  have pressure : N.totient ≤ S.card*E.card := by
    rw [← same,pow_two,mul_assoc,mul_comm N.totient] at en
    exact Nat.le_of_mul_le_mul_left en hd.1.card_pos
  have n : S.card*S.card=N := by rwa [same] at sz ⊢
  by_cases small : 3*N.totient ≤ N
  · nlinarith
  have big : S.card ≤ 3*E.card := by
    apply Nat.le_of_mul_le_mul_left _ hd.1.card_pos
    rw [n,mul_left_comm]
    omega
  have sub : E ⊆ S := filter_subset _ _
  have cnt := unitCount hl d d3 sub (fun x hx y hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) us
  obtain ⟨k,eq,h⟩ := estimate (ZMod.castHom d3 (ZMod 3)) sub big
  apply numeric3 n pressure eq
  omega

end Thirds

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := Thirds.solve
