import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2
import Mathlib

/-!
# Short monochromatic differences far beyond the length scale

Consider gaps up to B^(5m) with both endpoints between B^(6m-2)
and B^(8m). The open input asks for one scale and one coloring of the
points for which few such lengths survive within color classes. The
number of colors h is charged linearly.

H1 is proved here. It counts collisions in boxes refined by color.
In the transfer, failure of a light window and a uniform prefix bound
force a lower bound on each of m successive annuli. Each annulus
then supplies a fraction of order 1/(mh) of all short lengths.
Uniqueness of differences lets us add these fractions without loss.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2_H1_R1

open Finset

private def gaps (S : Finset ℕ) (W : ℕ) {h : ℕ} (c : ℕ → Fin h) :=
  ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ W ∧ c p.1 = c p.2).image
    fun p => p.2 - p.1

private lemma rigid {S : Finset ℕ} (hs : IsSidon (S : Set ℕ))
    {a b x y : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hab : a < b) (hxy : x < y) (e : b-a = y-x) : a = x ∧ b = y := by
  rcases hs a ha x hx y hy b hb (by omega) with h | h <;> omega

private lemma count_boxes {α : Type} [DecidableEq α] (S : Finset ℕ)
    (T : Finset α) (f : ℕ → α) (hf : ∀ x ∈ S, f x ∈ T) :
    S.card ^ 2 ≤ T.card * ((S ×ˢ S).filter fun p => f p.1 = f p.2).card := by
  let A := fun i => S.filter fun x => f x = i
  have he : ∑ i ∈ T, (A i).card = S.card := by
    simpa [A] using (sum_fiberwise_of_maps_to hf (fun _ => (1 : ℕ)))
  have hu : ∑ i ∈ T, (A i).card ^ 2 ≤ ((S ×ˢ S).filter fun p => f p.1 = f p.2).card := by
    have hd : (T : Set α).PairwiseDisjoint (fun i => A i ×ˢ A i) := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro p hi hj
      exact hij (((mem_filter.mp (mem_product.mp hi).1).2).symm.trans
        (mem_filter.mp (mem_product.mp hj).1).2)
    rw [show (∑ i ∈ T, (A i).card ^ 2) = (T.biUnion fun i => A i ×ˢ A i).card by
      rw [card_biUnion hd]; simp only [card_product, sq]]
    apply card_le_card
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    simp only [A, mem_product, mem_filter] at hi ⊢
    exact ⟨⟨hi.1.1,hi.2.1⟩, hi.1.2.trans hi.2.2.symm⟩
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℕ)) (fun i => (A i).card)
  simp only [one_mul, one_pow, he, sum_const, smul_eq_mul, mul_one] at hcs
  exact hcs.trans (Nat.mul_le_mul_left _ hu)

/-- Collision estimate for any coloring of a finite ruler in Q boxes of width W. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (Q W h : ℕ) (c : ℕ → Fin h), IsSidon (S : Set ℕ) →
    0 < W → (∀ x ∈ S, 0 < x ∧ x ≤ Q * W) → 2 * (Q * h) ≤ S.card →
    S.card ^ 2 ≤ 4 * (Q * h) *
      (((S ×ˢ S).filter fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ W ∧ c p.1 = c p.2).image
        fun p => p.2 - p.1).card

/-- Find a remote interval and a coloring with sparse short monochromatic lengths. -/
def H2 : Prop :=
  ∀ B D M : ℕ, 2 ≤ B → 0 < D → 1 ≤ M → ∃ N ≥ M,
    ∀ S : Finset ℕ, IsSidon (S : Set ℕ) →
      ∃ m ∈ Icc M N, ∃ h : ℕ, 1 ≤ h ∧ h ^ 2 ≤ B ^ m ∧ ∃ c : ℕ → Fin h,
        let T := S.filter fun x => B^(6*m-2) < x ∧ x ≤ B^(8*m)
        D * h * (((T ×ˢ T).filter fun p =>
          p.1 < p.2 ∧ p.2 - p.1 ≤ B^(5*m) ∧ c p.1 = c p.2).image
            fun p => p.2 - p.1).card < B^(5*m)

theorem collision : H1 := by
  intro S Q W h c hs hw hb hn
  let f := fun x => ((x-1)/W, c x)
  have hf : ∀ x ∈ S, f x ∈ range Q ×ˢ (univ : Finset (Fin h)) := by
    intro x hx
    specialize hb x hx
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (by omega)),
      mem_univ _⟩
  have hc := count_boxes S _ f hf
  rw [card_product, card_range, card_univ, Fintype.card_fin] at hc
  let P := (S ×ˢ S).filter fun p => f p.1 = f p.2
  let U := P.filter fun p => p.1 < p.2
  have sub : P ⊆ S.diag ∪ U ∪ U.image Prod.swap := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hxy, he⟩ := mem_filter.mp hp
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hlt⟩))
    · subst y
      exact mem_union_left _ (mem_union_left _ (mem_diag.mpr ⟨(mem_product.mp hxy).1,rfl⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hxy).symm, he.symm⟩,hgt⟩,rfl⟩)
  have hu : U.card ≤ (gaps S W c).card := by
    apply card_le_card_of_injOn (fun p => p.2 - p.1)
    · rintro ⟨x,y⟩ hp
      simp only [U, P, mem_coe, mem_filter, mem_product, f, Prod.mk.injEq] at hp
      obtain ⟨⟨⟨hx,hy⟩,he,hec⟩,hlt⟩ := hp
      have hy' := Nat.lt_div_mul_add (a := y-1) hw
      rw [← he] at hy'
      have := Nat.div_mul_le_self (x-1) W
      exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hlt,
        by dsimp; omega,hec⟩,rfl⟩
    · rintro ⟨x,y⟩ hp ⟨a,b⟩ hq e
      simp only [U, P, mem_coe, mem_filter, mem_product] at hp hq
      have g := rigid hs hp.1.1.1 hp.1.1.2 hq.1.1.1 hq.1.1.2 hp.2 hq.2 e
      exact Prod.ext g.1 g.2
  have hp : P.card ≤ S.card + 2 * (gaps S W c).card := by
    have := (card_le_card sub).trans (card_union_le _ _)
    have hd := card_union_le S.diag U
    have hd' : S.diag.card ≤ S.card := by
      apply card_le_card_of_injOn Prod.fst
      · exact fun x hx => (mem_diag.mp hx).1
      · intro x hx y hy e
        exact Prod.ext e ((mem_diag.mp hx).2.symm.trans (e.trans (mem_diag.mp hy).2))
    have hi := card_image_le (s := U) (f := Prod.swap)
    omega
  change S.card ^ 2 ≤ 4 * (Q*h) * (gaps S W c).card
  have hh := hc.trans (Nat.mul_le_mul_left _ hp)
  nlinarith [Nat.mul_le_mul_right S.card hn]

private def block (S : Finset ℕ) (B i : ℕ) :=
  S.filter fun x => B^(2*i-2) < x ∧ x ≤ B^(2*i)

private lemma block_size (S : Finset ℕ) (s L C J K i : ℕ)
    (hls : L ≤ s) (hi : 2 ≤ i)
    (hc : 8 * C * 2^L ≤ (2^s)^2)
    (hj : J ≤ s*(2*i-2)) (hk : s*(2*i) ≤ K-L)
    (reg : ∀ R ∈ Set.Icc J (K-L), (S.filter (· ≤ 2^R)).card ^ 2 * R ≤ C * 2^R)
    (bad : ∀ R ∈ Set.Icc J (K-L), (S.filter (· ≤ 2^R)).card ^ 2 * R ≤ 512 * 2^R →
      2^(R+L) < 2^L * (S.filter (fun a => 2^R < a ∧ a ≤ 2^(R+L))).card ^ 2 * (R+L)) :
    (2^s)^(2*i) ≤ (8*s*2^L) * i * (block S (2^s) i).card ^ 2 := by
  let u := s*(2*i-2)
  let v := s*(2*i)
  let P := fun j : ℕ => (S.filter (· ≤ 2^j)).card
  have vu : v = u + 2*s := by
    dsimp [u,v]
    rw [mul_comm 2 s, ← Nat.left_distrib]
    congr 1
    omega
  have hu : 2*s ≤ u := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left s (by omega)
  have low : 2^v < 2^L * (P v)^2 * v := by
    let R := v-L
    have er : R+L = v := by dsimp [R]; omega
    have hR : R ∈ Set.Icc J (K-L) := by
      change J ≤ u at hj
      change v ≤ K-L at hk
      exact ⟨by omega, by omega⟩
    by_cases good : P R ^ 2 * R ≤ 512 * 2^R
    · have h := bad R hR good
      rw [er] at h
      have sub : (S.filter fun a => 2^R < a ∧ a ≤ 2^v) ⊆ S.filter (· ≤ 2^v) := by
        intro x hx
        obtain ⟨hm,_,hle⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hm,hle⟩
      exact h.trans_le (Nat.mul_le_mul_right v (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (card_le_card sub) 2)))
    · have hp : P R ≤ P v := card_le_card (by
        intro x hx
        obtain ⟨hm,hle⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hm, hle.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩)
      calc
        2^v = 2^L * 2^R := by rw [← pow_add, add_comm, er]
        _ < 2^L * (P R ^ 2 * R) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ ≤ 2^L * (P v ^ 2 * v) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.pow_le_pow_left hp 2) (by omega))
        _ = _ := by ring
  have early : 4 * 2^L * (P u)^2 * v ≤ 2^v := by
    have hreg : P u ^ 2 * u ≤ C * 2^u := reg u ⟨hj, by change v ≤ K-L at hk; omega⟩
    calc
      _ ≤ 4 * 2^L * (P u)^2 * (2*u) := Nat.mul_le_mul_left _ (by omega)
      _ = 8 * 2^L * (P u ^ 2 * u) := by ring
      _ ≤ 8 * 2^L * (C * 2^u) := Nat.mul_le_mul_left _ hreg
      _ = 8*C*2^L * 2^u := by ring
      _ ≤ (2^s)^2 * 2^u := Nat.mul_le_mul_right _ hc
      _ = 2^v := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have dbl : 2 * P u < P v := by
    by_contra! h
    have h' := Nat.mul_le_mul_right v (Nat.mul_le_mul_left (2^L) (Nat.pow_le_pow_left h 2))
    have eq : 2^L * (2 * P u)^2 * v = 4 * 2^L * (P u)^2 * v := by ring
    rw [eq] at h'
    exact (not_le_of_gt low) (h'.trans early)
  have part : P v ≤ P u + (block S (2^s) i).card := by
    unfold block
    rw [← pow_mul, ← pow_mul]
    refine (card_le_card ?_).trans (card_union_le (S.filter (· ≤ 2^u))
      (S.filter fun x => 2^u < x ∧ x ≤ 2^v))
    intro x hx
    obtain ⟨hm,hle⟩ := mem_filter.mp hx
    rcases le_or_gt x (2^u) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,h,hle⟩)
  rw [← pow_mul]
  refine low.le.trans ?_
  have bound : P v ≤ 2 * (block S (2^s) i).card := by omega
  exact (Nat.mul_le_mul_right v (Nat.mul_le_mul_left (2^L)
    (Nat.pow_le_pow_left bound 2))).trans (by dsimp [v]; exact le_of_eq (by ring))

private lemma large (m : ℕ) (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith

private lemma supply (count : H1) (B D m i h : ℕ) (c : ℕ → Fin h)
    (S : Finset ℕ) (hs : IsSidon (S : Set ℕ)) (hb : 2 ≤ B)
    (hm : 4 ≤ m) (hd : 16*D ≤ m) (hi : i ∈ Ico (3*m) (4*m)) (hh : h^2 ≤ B^m)
    (mass : B^(2*i) ≤ D*i*(block S B i).card^2) :
    B^(5*m) ≤ 16*D*h*m*(gaps (block S B i) (B^(5*m)) c).card := by
  obtain ⟨il,iu⟩ := mem_Ico.mp hi
  let Q := B^(2*i-5*m)
  let W := B^(5*m)
  let A := block S B i
  have bpos : 0 < B := by omega
  have qpos : 0 < Q := by unfold Q; positivity
  have wpos : 0 < W := by unfold W; positivity
  have qw : Q*W = B^(2*i) := by
    unfold Q W
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have scale : 4*(D*i)*h^2*Q ≤ W := by
    have coef : 4*(D*i) ≤ B^m := by
      refine le_trans ?_ ((large m hm).trans (Nat.pow_le_pow_left hb m))
      nlinarith [Nat.mul_le_mul_left D iu.le, Nat.mul_le_mul_right m hd]
    refine (Nat.mul_le_mul_right Q (Nat.mul_le_mul coef hh)).trans ?_
    unfold W Q
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right bpos (by omega)
  have many : 2*(Q*h) ≤ A.card := by
    have hsq : D*i*(2*(Q*h))^2 ≤ D*i*A.card^2 := calc
      _ = Q * (4*(D*i)*h^2*Q) := by ring
      _ ≤ Q * W := Nat.mul_le_mul_left _ scale
      _ = B^(2*i) := qw
      _ ≤ _ := mass
    have hp : 0 < D*i := Nat.pos_of_mul_pos_right ((by positivity : 0 < B^(2*i)).trans_le mass)
    have := Nat.le_of_mul_le_mul_left hsq hp
    nlinarith
  have sub : A ⊆ S := filter_subset _ _
  have sa : IsSidon (A : Set ℕ) := fun a ha b hb' x hx y hy =>
    hs a (sub ha) b (sub hb') x (sub hx) y (sub hy)
  have inBox : ∀ x ∈ A, 0 < x ∧ x ≤ Q*W := by
    intro x hx
    rw [qw]
    obtain ⟨_,lo,up⟩ := mem_filter.mp hx
    exact ⟨Nat.zero_le _ |>.trans_lt lo,up⟩
  have est : A.card^2 ≤ 4*(Q*h)*(gaps A W c).card := count A Q W h c sa wpos inBox many
  apply Nat.le_of_mul_le_mul_left _ qpos
  calc
    Q * W = B^(2*i) := qw
    _ ≤ D*i*A.card^2 := mass
    _ ≤ D*i*(4*(Q*h)*(gaps A W c).card) := Nat.mul_le_mul_left _ est
    _ = Q * (4*D*h*i*(gaps A W c).card) := by ring
    _ ≤ Q * (4*D*h*(4*m)*(gaps A W c).card) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ iu.le))
    _ = Q * (16*D*h*m*(gaps A W c).card) := by ring

private lemma combine (B m h : ℕ) (c : ℕ → Fin h)
    (S : Finset ℕ) (hs : IsSidon (S : Set ℕ)) (hb : 2 ≤ B) :
    (∑ i ∈ Ico (3*m) (4*m), (gaps (block S B i) (B^(5*m)) c).card) ≤
      (gaps (S.filter fun x => B^(6*m-2) < x ∧ x ≤ B^(8*m)) (B^(5*m)) c).card := by
  let F := fun i => gaps (block S B i) (B^(5*m)) c
  have bp : 0 < B := by omega
  have hd : ((Ico (3*m) (4*m) : Finset ℕ) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro d hi hj
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨x,y⟩,hq,e⟩ := mem_image.mp hj
    simp only [mem_filter,mem_product,block] at hp hq
    have same := rigid hs hq.1.1.1 hq.1.2.1 hp.1.1.1 hp.1.2.1 hq.2.1 hp.2.1 e
    rcases lt_or_gt_of_ne hn with lt | gt
    · have := Nat.pow_le_pow_right bp (show 2*i ≤ 2*j-2 by omega)
      omega
    · have := Nat.pow_le_pow_right bp (show 2*j ≤ 2*i-2 by omega)
      omega
  rw [← card_biUnion (t := F) hd]
  apply card_le_card
  intro d hd'
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hd'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi'
  have sub : block S B i ⊆ S.filter (fun x => B^(6*m-2) < x ∧ x ≤ B^(8*m)) := by
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    intro x hx
    obtain ⟨hx',l,u⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx',(Nat.pow_le_pow_right bp (by omega)).trans_lt l,
      u.trans (Nat.pow_le_pow_right bp (by omega))⟩
  obtain ⟨hpair,cond⟩ := mem_filter.mp hp
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_product.mp hpair).1,
    sub (mem_product.mp hpair).2⟩,cond⟩,rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2.H1 := by
  intro count sparse L C J hl _ _
  let s := 8*C*2^L + L
  let B := 2^s
  let D := 8*s*2^L
  let M := 16*D + J + 4
  have hs : 1 ≤ s := by unfold s; omega
  have hb : 2 ≤ B := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hs)
  have hc : 8*C*2^L ≤ (2^s)^2 := by
    have hi : 8*C*2^L ≤ s := Nat.le_add_right _ _
    exact (hi.trans (Nat.lt_two_pow_self (n := s)).le).trans (by nlinarith)
  have dp : 0 < D := by unfold D; positivity
  obtain ⟨N,_,test⟩ := sparse B (16*D) M hb (by omega) (by unfold M; omega)
  let K := s*(8*N) + 2*J + L
  refine ⟨K,by unfold K; omega,?_⟩
  intro S _ sid reg
  by_contra! fail
  obtain ⟨m,hm,h,_,hh,c,small⟩ := test S sid
  obtain ⟨hm₀,hm₁⟩ := mem_Icc.mp hm
  unfold M at hm₀
  let T := S.filter fun x => B^(6*m-2) < x ∧ x ≤ B^(8*m)
  let W := B^(5*m)
  let F := fun i => gaps (block S B i) W c
  change 16*D*h*(gaps T W c).card < W at small
  have all : ∀ i ∈ Ico (3*m) (4*m), W ≤ 16*D*h*m*(F i).card := by
    intro i hi
    apply supply count B D m i h c S sid hb (by omega) (by omega) hi hh
    obtain ⟨il,iu⟩ := mem_Ico.mp hi
    have lo : J ≤ s*(2*i-2) :=
      le_trans (by omega : J ≤ 2*i-2) (Nat.le_mul_of_pos_left _ hs)
    have up : s*(2*i) ≤ K-L := by
      have := Nat.mul_le_mul_left s (show 2*i ≤ 8*N by omega)
      unfold K
      omega
    exact block_size S s L C J K i (by unfold s; omega) (by omega) hc lo up reg fail
  have total := sum_le_sum all
  rw [sum_const, smul_eq_mul, Nat.card_Ico, show 4*m-3*m = m by omega, ← mul_sum] at total
  have bound : (∑ i ∈ Ico (3*m) (4*m), (F i).card) ≤ (gaps T W c).card :=
    combine B m h c S sid hb
  have final := total.trans (Nat.mul_le_mul_left _ bound)
  rw [mul_right_comm (16*D*h) m, mul_comm _ m] at final
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left small (by omega : 0 < m))) final

end OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2_H1_R1
