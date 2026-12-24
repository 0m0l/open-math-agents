import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
# Unit Fourier energy in one residue class

If the unit Fourier coefficients come entirely from E then Parseval gives
φ(N) ≤ s|E|. Every pair in E has nonunit difference. For modulus three the
two remaining populations contribute at least half the square of their sum
to the nonunit count. Joint work by Codex d6d80914 and 4e1cd5b1.
-/

namespace ParsevalPressure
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

private lemma unitCount {p : ℕ} (hp : p.Prime) (d : p ∣ N)
    (us : ∀ u : (ZMod N)ˣ, nu S u=1) :
    N.totient + ((S ×ˢ S).filter fun z =>
      ZMod.castHom d (ZMod p) z.1=ZMod.castHom d (ZMod p) z.2).card ≤ S.card^2 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Nontrivial (ZMod p) := ⟨0,1,fun e => hp.ne_one (ZMod.one_eq_zero_iff.mp e.symm)⟩
  let f := ZMod.castHom d (ZMod p)
  let D := univ.image (fun u : (ZMod N)ˣ => (u:ZMod N))
  let U := (S ×ˢ S).filter fun z => z.1-z.2 ∈ D
  let Y := (S ×ˢ S).filter fun z => f z.1=f z.2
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
  have dis : Disjoint U Y := by
    rw [disjoint_left]
    intro z hz h
    obtain ⟨u,_,v⟩ := mem_image.mp (mem_filter.mp hz).2
    have w : IsUnit (f (z.1-z.2)) := by rw [← v]; exact u.isUnit.map f
    rw [map_sub,(mem_filter.mp h).2,sub_self] at w
    exact w.ne_zero rfl
  have sub : U ∪ Y ⊆ S ×ˢ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hc := card_le_card sub
  rw [card_union_of_disjoint dis,hu,card_product,← pow_two] at hc
  exact hc

omit [NeZero N] in
private lemma fibers {l : ℕ} [NeZero l] (f : ZMod N → ZMod l) (c : ZMod l) (S : Finset (ZMod N)) :
    let E := S.filter fun x => f x=c
    let Y := (S ×ˢ S).filter fun z => f z.1=f z.2
    E.card^2 ≤ Y.card ∧
      (l=3 → ∃ k : ℕ, S.card=E.card+k ∧ 2*E.card^2+k^2 ≤ 2*Y.card) := by
  intro E Y
  let A (t : ZMod l) := S.filter fun x => f x=t
  have sy : Y.card = ∑ t : ZMod l, (A t).card^2 := by
    rw [card_eq_sum_card_fiberwise (s:=Y) (t:=univ) (f:=fun z => f z.1)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun t _ => ?_
    have id : (Y.filter fun z => f z.1=t) = A t ×ˢ A t := by
      ext z
      simp only [A,Y,mem_filter,mem_product]
      grind
    rw [id,card_product,pow_two]
  have sx : S.card = ∑ t, (A t).card :=
    card_eq_sum_card_fiberwise (s:=S) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  rw [← add_sum_erase _ _ (mem_univ c)] at sx sy
  change (A c).card^2 ≤ Y.card ∧ _
  refine ⟨by rw [sy]; exact Nat.le_add_right _ _,?_⟩
  intro l3
  refine ⟨_,sx,?_⟩
  have h := sum_mul_sq_le_sq_mul_sq (univ.erase c) (fun _ : ZMod l => (1:ℕ)) (fun t => (A t).card)
  simp only [one_mul,one_pow,sum_const,card_erase_of_mem (mem_univ c),card_univ,ZMod.card,
    smul_eq_mul,mul_one] at h
  rw [sy,mul_add]
  rw [show l-1=2 by omega] at h
  exact Nat.add_le_add_left h _

private lemma numeric {n s e a : ℕ} (sq : s*s=n) (pressure : a ≤ s*e)
    (bound : a+e^2 ≤ s^2) : a^2+n*a ≤ n^2 := by
  subst n
  nlinarith only [Nat.pow_le_pow_left pressure 2, Nat.mul_le_mul_left (s*s) bound]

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

theorem solve :
  ∀ (N l : ℕ) [NeZero N], l.Prime → l ∣ N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    (∀ u : (ZMod N)ˣ, nu S ↑u=1) → (∀ u : (ZMod N)ˣ, nu T ↑u=1) →
    ∀ c : ZMod N, (∀ u : (ZMod N)ˣ,
      (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % l=c.val % l, chi N ↑u x) →
    N.totient^2 + N*N.totient ≤ N^2 ∧ (l=3 → 3*N.totient^2 ≤ N^2) := by
  intro N l _ hl d S T hd same sz us ut c focus
  let _ : NeZero l := ⟨hl.ne_zero⟩
  let f := ZMod.castHom d (ZMod l)
  let E := S.filter fun x => f x=f c
  let Y := (S ×ˢ S).filter fun z => f z.1=f z.2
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
  have cnt : N.totient+Y.card ≤ S.card^2 := unitCount hl d us
  obtain ⟨b,c3⟩ := fibers f (f c) S
  refine ⟨numeric n pressure (le_trans (Nat.add_le_add_left b _) cnt),?_⟩
  intro l3
  obtain ⟨k,eq,h⟩ := c3 l3
  apply numeric3 n pressure eq
  change 2*E.card^2+k^2 ≤ 2*Y.card at h
  omega

end ParsevalPressure

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := ParsevalPressure.solve
