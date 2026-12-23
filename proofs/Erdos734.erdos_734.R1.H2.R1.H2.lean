import OMAReductions.R_Erdos734_erdos_734_R1_H2_R1
import Mathlib

/-!
# Exact-size restriction for the square-window criterion in Erdős problem 734

This proves the full sampling hypothesis under the square-window block histogram bound.
The square-window and restriction arguments are due to Cinna Davis:
https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/windows/
https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/restriction/
For related hypergeometric density ratio bounds see Dümbgen, Samworth and Wellner,
Theorem 2, https://arxiv.org/abs/1905.03009.
-/

open Finset
namespace Erdos734Sample
variable {v : ℕ}

/-- Exact number of samples with a prescribed pattern on a set of exposed points. -/
theorem pattern_count (U A : Finset (Fin v)) (sub : A ⊆ U) (k : ℕ) :
    (((univ : Finset (Fin v)).powersetCard (A.card+k)).filter (fun S => S ∩ U = A)).card =
      (v-U.card).choose k := by
  classical
  let Q := ((univ : Finset (Fin v)) \ U).powersetCard k
  have away {B} (hB : B ∈ Q) : Disjoint A B := by
    apply disjoint_left.mpr
    intro x ha hb
    exact (mem_sdiff.mp ((mem_powersetCard.mp hB).1 hb)).2 (sub ha)
  have inv {B} (hB : B ∈ Q) : (A ∪ B) \ U = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact (mem_union.mp hx).resolve_left (fun ha => hn (sub ha))
    · intro hx
      exact mem_sdiff.mpr ⟨mem_union_right _ hx,(mem_sdiff.mp ((mem_powersetCard.mp hB).1 hx)).2⟩
  have eq : ((univ : Finset (Fin v)).powersetCard (A.card+k)).filter (fun S => S ∩ U = A) =
      Q.image (fun B => A ∪ B) := by
    ext S
    constructor
    · intro h
      obtain ⟨hs,ha⟩ := mem_filter.mp h
      have cnt := card_sdiff_add_card_inter S U
      rw [ha] at cnt
      have hs' := (mem_powersetCard.mp hs).2
      refine mem_image.mpr ⟨S \ U,mem_powersetCard.mpr ⟨?_,by omega⟩,?_⟩
      · intro x hx
        exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
      · rw [←ha]
        ext x
        simp only [mem_union,mem_inter,mem_sdiff]
        tauto
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
      · rw [card_union_of_disjoint (away hB),(mem_powersetCard.mp hB).2]
      · ext x
        constructor
        · intro hx
          obtain ⟨hu,hxU⟩ := mem_inter.mp hx
          exact (mem_union.mp hu).resolve_right (fun hb => (mem_sdiff.mp ((mem_powersetCard.mp hB).1 hb)).2 hxU)
        · exact fun hx => mem_inter.mpr ⟨mem_union_left _ hx,sub hx⟩
  rw [eq,card_image_of_injOn]
  · simp [Q,card_sdiff_of_subset]
  · intro B hB C hC same
    simpa only [inv hB,inv hC] using congrArg (fun X => X \ U) same

/-- Multiplying the sample count by the common weight of one n-sample factors it into
the weight of the exposed pattern and the outside binomial mass. -/
theorem pattern_weight (U A : Finset (Fin v)) (sub : A ⊆ U) {k : ℕ} (hk : k ≤ v-U.card)
    (p q : ℝ) :
    ((((univ : Finset (Fin v)).powersetCard (A.card+k)).filter (fun S => S ∩ U = A)).card : ℝ) *
      p^(A.card+k)*q^(v-(A.card+k)) =
      (p^A.card*q^(U.card-A.card)) *
      ((v-U.card).choose k * p^k*q^(v-U.card-k)) := by
  have h₁ := card_le_card sub
  have h₂ : U.card ≤ v := by simpa using card_le_univ U
  rw [pattern_count U A sub k, show v-(A.card+k)=(U.card-A.card)+(v-U.card-k) by omega,
    pow_add,pow_add]
  ring

end Erdos734Sample

open Finset
namespace Erdos734Sample
variable {v n : ℕ}

/-- A bound on the maximum outside binomial mass relative to the full mass at n
gives domination for every event measurable on U. Use q = 1-p for probabilities. -/
theorem exact_vs_independent (U : Finset (Fin v)) (X : Finset (Finset (Fin v)))
    (hn : n ≤ v) {p q D : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 ≤ D)
    (cap : ∀ k ≤ v-U.card, ((v-U.card).choose k : ℝ)*p^k*q^(v-U.card-k) ≤
      D*((v.choose n : ℝ)*p^n*q^(v-n))) :
    ((((univ : Finset (Fin v)).powersetCard n).filter (fun S => S ∩ U ∈ X)).card : ℝ) /
      (v.choose n : ℝ) ≤ D * ∑ A ∈ X, p^A.card * q^(U.card-A.card) := by
  classical
  let P := (univ : Finset (Fin v)).powersetCard n
  let F := fun A : Finset (Fin v) => P.filter (fun S => S ∩ U = A)
  let w := fun A : Finset (Fin v) => p^A.card * q^(U.card-A.card)
  let mass := p^n*q^(v-n)
  have eq : P.filter (fun S => S ∩ U ∈ X) = X.biUnion F := by
    ext S
    constructor
    · intro h
      obtain ⟨hs,hit⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨S ∩ U,hit,mem_filter.mpr ⟨hs,rfl⟩⟩
    · intro h
      obtain ⟨A,ha,hs⟩ := mem_biUnion.mp h
      obtain ⟨hP,id⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hP,id ▸ ha⟩
  have sep : (X : Set (Finset (Fin v))).PairwiseDisjoint F := by
    intro A _ B _ ne
    apply disjoint_left.mpr
    intro S ha hb
    exact ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have single (A) : ((F A).card : ℝ) * mass ≤ w A * (D*((v.choose n : ℝ)*mass)) := by
    rcases (F A).eq_empty_or_nonempty with he|⟨S,hs⟩
    · rw [he]; simp only [card_empty,Nat.cast_zero,zero_mul]
      dsimp [w,mass]; positivity
    obtain ⟨hP,e⟩ := mem_filter.mp hs
    have nc : S.card = n := (mem_powersetCard.mp hP).2
    have sub : A ⊆ U := e ▸ inter_subset_right
    let k := (S \ U).card
    have decomp : n = A.card+k := by
      have h := card_sdiff_add_card_inter S U
      rw [e,nc] at h; dsimp [k]; omega
    have sk : S \ U ⊆ (univ : Finset (Fin v)) \ U := by
      exact fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
    have hk : k ≤ v-U.card := by simpa [k,card_sdiff_of_subset] using card_le_card sk
    have weight : ((F A).card : ℝ)*mass = w A * ((v-U.card).choose k*p^k*q^(v-U.card-k)) := by
      dsimp [F,P,mass,w]
      rw [decomp,←mul_assoc,pattern_weight U A sub hk]
    rw [weight]
    exact mul_le_mul_of_nonneg_left (by simpa [mass,mul_assoc] using cap k hk) (by dsimp [w]; positivity)
  change ((P.filter _).card : ℝ) / (v.choose n : ℝ) ≤ D * ∑ A ∈ X, w A
  rw [eq,card_biUnion sep,Nat.cast_sum]
  apply (div_le_iff₀ (show 0 < (v.choose n : ℝ) by exact_mod_cast Nat.choose_pos hn)).mpr
  apply le_of_mul_le_mul_right (a := mass) _ (by dsimp [mass]; positivity)
  rw [sum_mul]
  calc
    _ ≤ ∑ A ∈ X, w A * (D*((v.choose n : ℝ)*mass)) := sum_le_sum fun A _ => single A
    _ = _ := by rw [←sum_mul]; ring

end Erdos734Sample

/- Finite binomial mass comparison under deletion of coordinates. -/

namespace Erdos734Binomial

noncomputable def mass (m k : ℕ) (p q : ℝ) : ℝ := m.choose k * p^k * q^(m-k)

theorem mass_nonneg (m k : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ mass m k p q := by unfold mass; positivity

/-- The ratio identity for adjacent success counts, written without division. -/
theorem adjacent {m k : ℕ} (hk : k < m) (p q : ℝ) :
    ((k:ℝ)+1)*q*mass m (k+1) p q = ((m:ℝ)-k)*p*mass m k p q := by
  have eq := Nat.choose_succ_right_eq m k
  have e : (m.choose (k+1):ℝ)*((k:ℝ)+1) = (m.choose k:ℝ)*((m:ℝ)-k) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk.le] using congrArg (Nat.cast : ℕ → ℝ) eq
  unfold mass
  rw [show m-k=m-(k+1)+1 by omega,pow_succ q,pow_succ p]
  linear_combination (p*p^k*q*q^(m-(k+1)))*e

/-- At an integer mean, the binomial probability attains its maximum there. -/
theorem mode {v n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (sum : p+q=1)
    (mean : (v:ℝ)*p=n) (hn : n ≤ v) {k : ℕ} (hk : k ≤ v) :
    mass v k p q ≤ mass v n p q := by
  have up (i : ℕ) (hi : i<n) : mass v i p q ≤ mass v (i+1) p q := by
    have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    have coef : ((i:ℝ)+1)*q ≤ ((v:ℝ)-i)*p := by
      nlinarith only [mean,sum,hi',hp,congrArg (fun x : ℝ => (i:ℝ)*x) sum]
    apply le_of_mul_le_mul_left (a := ((i:ℝ)+1)*q) _ (by positivity)
    rw [adjacent (hi.trans_le hn)]
    exact mul_le_mul_of_nonneg_right coef (mass_nonneg _ _ hp.le hq.le)
  have down (i : ℕ) (hi : n ≤ i) (hiv : i<v) : mass v (i+1) p q ≤ mass v i p q := by
    have hi' : (n:ℝ) ≤ i := by exact_mod_cast hi
    have coef : ((v:ℝ)-i)*p ≤ ((i:ℝ)+1)*q := by
      nlinarith only [mean,sum,hi',hq,congrArg (fun x : ℝ => (i:ℝ)*x) sum]
    apply le_of_mul_le_mul_left (a := ((i:ℝ)+1)*q) _ (by positivity)
    rw [adjacent hiv]
    exact mul_le_mul_of_nonneg_right coef (mass_nonneg _ _ hp.le hq.le)
  rcases le_total k n with h | h
  · exact Nat.decreasingInduction' (P := fun i => mass v i p q ≤ mass v n p q)
      (fun i hi _ ih => (up i hi).trans ih) h le_rfl
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (down i hi (by omega)).trans (ih (by omega))

/-- Delete a uniformly chosen trial. The two possible old success counts give a
positive interpolation identity for each mass at the smaller order. -/
theorem deletion {m k : ℕ} (hk : k ≤ m) {p q : ℝ} (sum : p+q=1) :
    ((m:ℝ)+1)*mass m k p q =
      ((m:ℝ)+1-k)*mass (m+1) k p q + ((k:ℝ)+1)*mass (m+1) (k+1) p q := by
  have e₁ : (m.choose k:ℝ)*((m:ℝ)+1) = ((m+1).choose k:ℝ)*((m:ℝ)+1-k) := by
    simpa only [Nat.cast_mul,Nat.cast_sub (show k ≤ m+1 by omega),Nat.cast_add,Nat.cast_one] using
      congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq m k)
  have e₂ : ((m:ℝ)+1)*(m.choose k:ℝ) = ((m+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  unfold mass
  rw [show m+1-k=(m-k)+1 by omega,show m+1-(k+1)=m-k by omega,pow_succ q,pow_succ p]
  linear_combination (p^k*q^(m-k)*q)*e₁ + (p^k*q^(m-k)*p)*e₂ -
    ((m+1:ℝ)*(m.choose k:ℝ)*p^k*q^(m-k))*sum

/-- A uniform envelope at v gives an envelope at every smaller m, with the
explicit factor (v+1)/(m+1). -/
theorem smaller {v : ℕ} {p q C : ℝ} (sum : p+q=1) (cap : ∀ j ≤ v, mass v j p q ≤ C)
    {m : ℕ} (hm : m ≤ v) :
    ∀ k ≤ m, ((m:ℝ)+1)*mass m k p q ≤ ((v:ℝ)+1)*C := by
  apply Nat.decreasingInduction' (P := fun l => ∀ k ≤ l, ((l:ℝ)+1)*mass l k p q ≤ ((v:ℝ)+1)*C) _ hm
  · intro k hk
    exact mul_le_mul_of_nonneg_left (cap k hk) (by positivity)
  · intro l _ _ ih k hk
    have h₁ := ih k (by omega)
    have h₂ := ih (k+1) (by omega)
    push_cast at h₁ h₂
    have hk' : (k:ℝ) ≤ l := by exact_mod_cast hk
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (l:ℝ)+1-k by linarith)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (k:ℝ)+1 by positivity)
    rw [deletion hk sum]
    apply le_of_mul_le_mul_left (a := (l:ℝ)+2) _ (by positivity)
    nlinarith only [h₃,h₄]

end Erdos734Binomial

open Finset
namespace Erdos734Sample
open Erdos734Binomial

/-- For an exact n-point sample, every event on a fixed set U has probability at
most (v+1)/(v-|U|+1) times its independent Bernoulli probability, at p=n/v. -/
theorem finite_population_bound {v n : ℕ} (hn₀ : 0 < n) (hn : n < v)
    (U : Finset (Fin v)) (X : Finset (Finset (Fin v))) :
    let p := (n:ℝ)/v
    ((((univ : Finset (Fin v)).powersetCard n).filter (fun S => S ∩ U ∈ X)).card : ℝ) /
      (v.choose n : ℝ) ≤ ((v:ℝ)+1)/((v-U.card:ℕ)+1:ℝ) *
        ∑ A ∈ X, p^A.card * (1-p)^(U.card-A.card) := by
  dsimp only
  let p := (n:ℝ)/v
  have vp : (0:ℝ) < v := by exact_mod_cast hn₀.trans hn
  have np : (0:ℝ) < n := by exact_mod_cast hn₀
  have hp : 0 < p := div_pos np vp
  have hp' : p < 1 := (div_lt_one vp).mpr (by exact_mod_cast hn)
  have hq : 0 < 1-p := sub_pos.mpr hp'
  have mean : (v:ℝ)*p=n := by dsimp [p]; field_simp
  have sum : p+(1-p)=1 := by ring
  let m := v-U.card
  apply exact_vs_independent U X hn.le hp hq (by positivity)
  intro k hk
  have upper := smaller sum (fun j hj => mode hp hq sum mean hn.le hj) (Nat.sub_le v U.card) k hk
  change mass m k p (1-p) ≤ ((v:ℝ)+1)/((m:ℝ)+1) * mass v n p (1-p)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simpa only [mul_comm (mass m k p (1-p))] using upper

theorem half_population_bound {v n : ℕ} (hn₀ : 0 < n) (hn : n < v)
    (U : Finset (Fin v)) (X : Finset (Finset (Fin v))) (half : 2*U.card ≤ v) :
    let p := (n:ℝ)/v
    ((((univ : Finset (Fin v)).powersetCard n).filter (fun S => S ∩ U ∈ X)).card : ℝ) /
      (v.choose n : ℝ) ≤ 2 * ∑ A ∈ X, p^A.card * (1-p)^(U.card-A.card) := by
  dsimp only
  apply (finite_population_bound hn₀ hn U X).trans
  apply mul_le_mul_of_nonneg_right
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [Nat.cast_sub (by omega : U.card ≤ v)]
    have h : (2:ℝ)*U.card ≤ v := by exact_mod_cast half
    linarith
  · apply sum_nonneg
    intro A _
    have h : (n:ℝ)/v < 1 :=
      (div_lt_one (by exact_mod_cast hn₀.trans hn)).mpr (by exact_mod_cast hn)
    positivity

end Erdos734Sample

/- Finite-product Bernoulli expectations on disjoint sets of coordinates. -/
namespace Erdos734Cube
open Finset
variable {α : Type*} [DecidableEq α]

noncomputable def wt (U S : Finset α) (p q : ℝ) := p^S.card * q^(U.card-S.card)
noncomputable def avg (U : Finset α) (p q : ℝ) (f : Finset α → ℝ) :=
  ∑ S ∈ U.powerset, wt U S p q * f S

theorem norm (U : Finset α) {p q : ℝ} (h : p+q=1) :
    (∑ S ∈ U.powerset, wt U S p q) = 1 := by
  have eq := prod_add (fun _ : α => p) (fun _ : α => q) U
  simp only [h,prod_const_one,prod_const] at eq
  rw [eq]
  apply sum_congr rfl
  intro S hS
  simp [wt,card_sdiff_of_subset (mem_powerset.mp hS)]

theorem split (U V : Finset α) (h : Disjoint U V) (p q : ℝ) (f : Finset α → ℝ) :
    avg (U ∪ V) p q f =
      ∑ A ∈ U.powerset, wt U A p q * avg V p q (fun B => f (A ∪ B)) := by
  have left {A B : Finset α} (hA : A ⊆ U) (hB : B ⊆ V) : (A ∪ B) ∩ U = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨hab,hu⟩ := mem_inter.mp hx
      exact (mem_union.mp hab).resolve_right (fun hb => disjoint_left.mp h hu (hB hb))
    · exact fun hx => mem_inter.mpr ⟨mem_union_left _ hx,hA hx⟩
  have right {A B : Finset α} (hA : A ⊆ U) (hB : B ⊆ V) : (A ∪ B) ∩ V = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨hab,hv⟩ := mem_inter.mp hx
      exact (mem_union.mp hab).resolve_left (fun ha => disjoint_left.mp h (hA ha) hv)
    · exact fun hx => mem_inter.mpr ⟨mem_union_right _ hx,hB hx⟩
  have reconstruct {S : Finset α} (hs : S ⊆ U ∪ V) : (S ∩ U) ∪ (S ∩ V) = S := by
    ext x
    simp only [mem_union,mem_inter]
    exact ⟨fun h => h.elim And.left And.left,fun hx => (mem_union.mp (hs hx)).imp (And.intro hx) (And.intro hx)⟩
  unfold avg
  simp_rw [mul_sum]
  rw [←sum_product']
  apply sum_bij' (fun S _ => (S ∩ U,S ∩ V)) (fun AB _ => AB.1 ∪ AB.2)
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro AB hm
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha) (mem_powerset.mp hb))
  · intro S hS
    exact reconstruct (mem_powerset.mp hS)
  · rintro ⟨A,B⟩ he
    obtain ⟨hA,hB⟩ := mem_product.mp he
    exact Prod.ext (left (mem_powerset.mp hA) (mem_powerset.mp hB))
      (right (mem_powerset.mp hA) (mem_powerset.mp hB))
  · intro S hS
    have rebuild :=  reconstruct (mem_powerset.mp hS)
    have dj : Disjoint (S ∩ U) (S ∩ V) := h.mono inter_subset_right inter_subset_right
    have hc : S.card = (S ∩ U).card+(S ∩ V).card := by rw [←card_union_of_disjoint dj,rebuild]
    have comp : (U∪V).card-S.card = (U.card-(S∩U).card)+(V.card-(S∩V).card) := by
      rw [card_union_of_disjoint h,hc]
      have h₁ := card_le_card (show S ∩ U ⊆ U from inter_subset_right)
      have h₂ := card_le_card (show S ∩ V ⊆ V from inter_subset_right)
      omega
    dsimp only
    rw [rebuild]
    unfold wt
    rw [comp,hc]
    simp only [pow_add]
    ring

omit [DecidableEq α] in
/-- The exact probability of a single block furnishing d private successes. -/
theorem exact_card (U : Finset α) (p q : ℝ) (d : ℕ) :
    avg U p q (fun S => if S.card=d then 1 else 0) =
      U.card.choose d * p^d * q^(U.card-d) := by
  unfold avg
  simp only [mul_ite,mul_one,mul_zero,←sum_filter]
  have eq : U.powerset.filter (fun S => S.card=d) = U.powersetCard d := by ext; simp
  rw [eq]
  calc
    _ = ∑ _S ∈ U.powersetCard d, p^d*q^(U.card-d) :=
      sum_congr rfl fun S hS => by simp [wt,(mem_powersetCard.mp hS).2]
    _ = _ := by simp [mul_assoc]

end Erdos734Cube

open Finset
namespace Erdos734Cube
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem factor (T : Finset β) (V : β → Finset α) (p q : ℝ) (g : β → Finset α → ℝ)
    (sep : (T : Set β).PairwiseDisjoint V) :
    avg (T.biUnion V) p q (fun S => ∏ i ∈ T, g i (S ∩ V i)) =
      ∏ i ∈ T, avg (V i) p q (g i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [avg,wt]
  | @insert i T hi ih =>
    have sep' : (T : Set β).PairwiseDisjoint V := fun a ha b hb ne =>
      sep (mem_insert_of_mem ha) (mem_insert_of_mem hb) ne
    have dis (j) (hj : j ∈ T) : Disjoint (V i) (V j) :=
      sep (mem_insert_self ..) (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm
    have d := (disjoint_biUnion_right (V i) T V).mpr dis
    rw [biUnion_insert,split _ _ d,prod_insert hi,←ih sep']
    unfold avg
    rw [sum_mul]
    apply sum_congr rfl
    intro A hA
    rw [mul_assoc]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro B hB
    have ha := mem_powerset.mp hA
    have hb := mem_powerset.mp hB
    have left : (A ∪ B) ∩ V i = A := by
      rw [union_inter_distrib_right,inter_eq_left.mpr ha,
        disjoint_iff_inter_eq_empty.mp (d.symm.mono_left hb),union_empty]
    have right (j) (hj : j ∈ T) : (A ∪ B) ∩ V j = B ∩ V j := by
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp ((dis j hj).mono_left ha),empty_union]
    dsimp only
    rw [prod_insert hi,left,prod_congr rfl (fun j hj => congrArg (g j) (right j hj))]
    ring

end Erdos734Cube

open Finset
namespace Erdos734Cube
open Erdos734Binomial
variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem bin_shift (V : Finset α) (p q : ℝ) (a t : ℕ) :
    avg V p q (fun B => if a+B.card=t then 1 else 0) =
      if a ≤ t then mass V.card (t-a) p q else 0 := by
  by_cases h : a ≤ t
  · rw [if_pos h]
    change _ = (V.card.choose (t-a):ℝ)*p^(t-a)*q^(V.card-(t-a))
    rw [←exact_card V p q (t-a)]
    have eq (B : Finset α) : a+B.card=t ↔ B.card=t-a := by omega
    simp only [avg,eq]
  · have ne (B : Finset α) : ¬ a+B.card=t := by omega
    simp [avg,ne,h]

/-- Conditional on the points of E, the unexposed portions of the blocks
are disjoint. Scalar shifted-binomial caps therefore multiply. -/
theorem shared_points (T : Finset (Finset α)) (E : Finset α) (eIn : E ⊆ T.biUnion id)
    (sep : (T : Set (Finset α)).PairwiseDisjoint (fun B => B \ E))
    (t : ℕ) (w : Finset α → ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (one : p+q=1)
    (wn : ∀ B ∈ T, 0 ≤ w B)
    (cap : ∀ B ∈ T, ∀ j ≤ (B∩E).card, j ≤ t → mass (B \ E).card (t-j) p q ≤ w B) :
    avg (T.biUnion id) p q (fun S => ∏ B ∈ T, if (S∩B).card=t then 1 else 0) ≤
      ∏ B ∈ T, w B := by
  classical
  let V := fun B : Finset α => B \ E
  let U := T.biUnion V
  have dis : Disjoint E U := (disjoint_biUnion_right E T V).mpr (fun _ _ => disjoint_sdiff)
  have eq : T.biUnion id = E ∪ U := by
    ext x
    constructor
    · intro hx
      by_cases e : x ∈ E
      · exact mem_union_left _ e
      · obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hx
        exact mem_union_right _ (mem_biUnion.mpr ⟨B,hB,mem_sdiff.mpr ⟨hxB,e⟩⟩)
    · intro h
      rcases mem_union.mp h with e | r
      · exact eIn e
      · obtain ⟨B,hB,hx⟩ := mem_biUnion.mp r
        exact mem_biUnion.mpr ⟨B,hB,(mem_sdiff.mp hx).1⟩
  have cond (A) (hA : A ⊆ E) :
      avg U p q (fun S => ∏ B ∈ T, if ((A ∪ S)∩B).card=t then 1 else 0) ≤ ∏ B ∈ T, w B := by
    let g := fun (B Z : Finset α) => if (A∩B).card+Z.card=t then (1:ℝ) else 0
    have weights : avg U p q (fun S => ∏ B ∈ T, if ((A ∪ S)∩B).card=t then 1 else 0) =
        avg U p q (fun S => ∏ B ∈ T, g B (S∩V B)) := by
      apply sum_congr rfl
      intro S hS
      have sub := mem_powerset.mp hS
      have ds : Disjoint A S := dis.mono hA sub
      congr 1
      apply prod_congr rfl
      intro B _
      have er : S∩V B = S∩B := by
        ext x
        constructor
        · intro hx
          obtain ⟨hs,hb⟩ := mem_inter.mp hx
          exact mem_inter.mpr ⟨hs,(mem_sdiff.mp hb).1⟩
        · intro hx
          obtain ⟨hs,hb⟩ := mem_inter.mp hx
          exact mem_inter.mpr ⟨hs,mem_sdiff.mpr ⟨hb,fun hxE => disjoint_left.mp dis hxE (sub hs)⟩⟩
      dsimp [g]
      rw [er,union_inter_distrib_right,card_union_of_disjoint (ds.mono inter_subset_left inter_subset_left)]
    rw [weights,factor T V p q g sep]
    have ev (B) : avg (V B) p q (g B) =
        if (A∩B).card ≤ t then mass (V B).card (t-(A∩B).card) p q else 0 :=
      bin_shift (V B) p q (A∩B).card t
    apply prod_le_prod
    · intro B _
      rw [ev]; split <;> first | exact mass_nonneg _ _ hp hq | exact le_rfl
    · intro B hB
      rw [ev]; split
      · rename_i ht
        apply cap B hB _ _ ht
        exact card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2,hA (mem_inter.mp hx).1⟩)
      · exact wn B hB
  rw [eq,split E U dis]
  calc
    _ ≤ ∑ A ∈ E.powerset, wt E A p q * ∏ B ∈ T, w B := by
      apply sum_le_sum
      intro A hA
      exact mul_le_mul_of_nonneg_left (cond A (mem_powerset.mp hA)) (by dsimp [wt]; positivity)
    _ = _ := by rw [←sum_mul,norm E one,one_mul]

end Erdos734Cube

open Finset
namespace Erdos734Moment
open Erdos734Binomial Erdos734Cube Erdos734Sample DesignRestriction

/-- For a tuple of blocks covering at most half the points, the joint exact-size
sampling probability is bounded by twice a product of one-dimensional binomial
masses. A separate cap may be used for each original block size. -/
theorem tuple_bound {v n : ℕ} (hn₀ : 0 < n) (hn : n < v)
    {H : Finset (Finset (Fin v))} (design : H.IsPairwiseBalancedDesign)
    (T : Finset (Finset (Fin v))) (ht : T ⊆ H) (half : 2*(T.biUnion id).card ≤ v)
    (t : ℕ) (w : ℕ → ℝ) (wn : ∀ s, 0 ≤ w s)
    (caps : ∀ B ∈ T, ∀ j ≤ min T.card B.card, j ≤ t →
      mass (B.card-min T.card B.card) (t-j) ((n:ℝ)/v) (1-(n:ℝ)/v) ≤ w B.card) :
    ((((univ : Finset (Fin v)).powersetCard n).filter
      (fun S => ∀ B ∈ T, (B∩S).card=t)).card : ℝ) / (v.choose n : ℝ) ≤
      2 * ∏ B ∈ T, w B.card := by
  classical
  let U := T.biUnion id
  let P := (univ : Finset (Fin v)).powersetCard n
  let p := (n:ℝ)/v
  let q := 1-p
  let X := U.powerset.filter (fun A => ∀ B ∈ T, (A∩B).card=t)
  have sub (B) (hB : B ∈ T) : B ⊆ U := by
    intro x hx
    exact mem_biUnion.mpr ⟨B,hB,hx⟩
  have event : P.filter (fun S => S∩U ∈ X) = P.filter (fun S => ∀ B ∈ T, (B∩S).card=t) := by
    ext S
    simp only [X,mem_filter,mem_powerset]
    constructor
    · rintro ⟨hs,_,good⟩
      refine ⟨hs,fun B hB => ?_⟩
      simpa only [inter_assoc,inter_eq_right.mpr (sub B hB),inter_comm S B] using good B hB
    · rintro ⟨hs,good⟩
      refine ⟨hs,inter_subset_right,fun B hB => ?_⟩
      simpa only [inter_assoc,inter_eq_right.mpr (sub B hB),inter_comm S B] using good B hB
  have integral : (∑ A ∈ X, wt U A p q) =
      avg U p q (fun S => ∏ B ∈ T, if (S∩B).card=t then 1 else 0) := by
    unfold X avg
    rw [sum_filter]
    apply sum_congr rfl
    intro S _
    dsimp only
    by_cases yes : ∀ B ∈ T, (S∩B).card=t
    · rw [if_pos yes]
      rw [prod_eq_one (fun B hB => if_pos (yes B hB)),mul_one]
    · rw [if_neg yes]
      push Not at yes
      obtain ⟨B,hB,h⟩ := yes
      rw [prod_eq_zero hB (by simp [h]),mul_zero]
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by
    dsimp [q,p]
    have h : (n:ℝ)/v < 1 := (div_lt_one (by exact_mod_cast hn₀.trans hn)).mpr (by exact_mod_cast hn)
    linarith
  obtain ⟨E,inU,mark,sep⟩ := expose_tuple design T ht
  have ind := shared_points T E inU sep t (fun B => w B.card) hp hq
    (show p+q=1 by dsimp [q]; ring) (fun B _ => wn B.card) (by
      intro B hB j hj jt
      have count := card_sdiff_add_card_inter B E
      rw [mark B hB] at count hj
      rw [show (B \ E).card = B.card-min T.card B.card by omega]
      exact caps B hB j hj jt)
  have full := half_population_bound hn₀ hn U X half
  change ((P.filter (fun S => S∩U ∈ X)).card : ℝ)/(v.choose n : ℝ) ≤
    2*∑ A ∈ X, wt U A p q at full
  rw [event,integral] at full
  exact full.trans (mul_le_mul_of_nonneg_left ind (by norm_num))

end Erdos734Moment

/- Bounding the elementary symmetric sums that occur in binomial moments. -/
open Finset
namespace Erdos734Moment
variable {β : Type*} [DecidableEq β]

noncomputable def es (T : Finset β) (w : β → ℝ) (k : ℕ) :=
  ∑ s ∈ T.powersetCard k, ∏ j ∈ s, w j

theorem es_insert {T : Finset β} {a : β} (ha : a ∉ T) (w : β → ℝ) (k : ℕ) :
    es (insert a T) w (k+1) = es T w (k+1)+w a*es T w k := by
  classical
  have absent {s : Finset β} {l} (hs : s ∈ T.powersetCard l) : a ∉ s :=
    fun h => ha ((mem_powersetCard.mp hs).1 h)
  have dj : Disjoint (T.powersetCard (k+1)) ((T.powersetCard k).image (insert a)) := by
    apply disjoint_left.mpr
    intro s hs hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact absent hs (mem_insert_self ..)
  unfold es
  rw [powersetCard_succ_insert ha,sum_union dj,sum_image, mul_sum]
  · congr 1
    exact sum_congr rfl (fun u hu => prod_insert (absent hu))
  · intro s hs u hu eq
    simpa [absent hs,absent hu] using congrArg (fun X : Finset β => X.erase a) eq

/-- Repetitions and ordering can be added at a cost of a factor k!. -/
theorem elementary_bound (T : Finset β) (w : β → ℝ) (wn : ∀ i ∈ T, 0 ≤ w i) (k : ℕ) :
    (k.factorial:ℝ)*es T w k ≤ (∑ i ∈ T, w i)^k := by
  classical
  induction T using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [es]
    | succ k => simp [es,powersetCard_eq_empty.mpr (show (∅ : Finset β).card < k+1 by simp)]
  | @insert a T ha ih =>
    have wa : 0 ≤ w a := wn a (mem_insert_self ..)
    have wh : ∀ i ∈ T, 0 ≤ w i := fun i hi => wn i (mem_insert_of_mem hi)
    have ws := sum_nonneg wh
    cases k with
    | zero => simp [es]
    | succ k =>
      have first := ih wh (k+1)
      have second := ih wh k
      have lower := mul_le_mul_of_nonneg_left second
        (show (0:ℝ) ≤ ((k:ℝ)+1)*w a by positivity)
      have upper := pow_add_mul_le_add_pow ws (show 0 ≤ 2*(∑ i ∈ T, w i)+w a by positivity) (k+1)
      rw [es_insert ha, sum_insert ha,add_comm (w a)]
      push_cast at upper
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at first ⊢
      nlinarith only [first,lower,upper]

end Erdos734Moment

open Finset Filter
namespace Erdos734Moment

def order (b t : ℕ) := b+2*Nat.log 2 (t+2)

/-- The sum of the geometric failure budgets of all size classes is uniformly small. -/
theorem tail_sum (b n : ℕ) : (∑ t ∈ Icc 2 n, (2:ℝ)/2^(order b t)) ≤ 8/2^b := by
  let f := fun i : ℕ => (1:ℝ)/((i:ℝ)+1)
  have step (t : ℕ) : (2:ℝ)/2^(order b t) ≤ (8/2^b)*(f t-f (t+1)) := by
    let j := Nat.log 2 (t+2)
    have ht : (t:ℝ)+2 ≤ 2*(2:ℝ)^j := by
      have hi := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t+2)).le
      rw [pow_succ,mul_comm] at hi
      exact_mod_cast hi
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (t:ℝ)+2) ht 2
    change (2:ℝ)/2^(b+2*j) ≤ _
    rw [pow_add,Nat.mul_comm 2 j,pow_mul]
    dsimp [f]
    push_cast
    field_simp
    nlinarith only [hs,(show 0 ≤ (t:ℝ)+2 by positivity)]
  have mono (t : ℕ) : 0 ≤ f t-f (t+1) := by
    dsimp [f]; push_cast; apply sub_nonneg.mpr; gcongr; linarith
  calc
    _ ≤ ∑ t ∈ Icc 2 n, (8/2^b)*(f t-f (t+1)) := sum_le_sum (fun t _ => step t)
    _ = (8/2^b)*(∑ t ∈ Icc 2 n, (f t-f (t+1))) := (mul_sum ..).symm
    _ ≤ (8/2^b)*(∑ t ∈ range (n+1), (f t-f (t+1))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg (fun t h => mem_range.mpr (by have := (mem_Icc.mp h).2; omega))
      exact fun t _ _ => mono t
    _ ≤ _ := by
      rw [sum_range_sub']
      have hn : 0 ≤ f (n+1) := by dsimp [f]; positivity
      have f0 : f 0 = 1 := by norm_num [f]
      rw [f0]; nlinarith only [mul_nonneg (show 0 ≤ (8:ℝ)/2^b by positivity) hn]

/-- Logarithmic tuple lengths have union of size at most half the ground set for
all sufficiently large v when each block has fourth power at most v cubed. -/
theorem order_small (b : ℕ) : ∃ N : ℕ, ∀ v ≥ N, ∀ t ≤ v, (2*order b t)^4 ≤ v := by
  have rate := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 4 (by norm_num : (1:ℝ)<2)).bound
    (show (0:ℝ) < 1/(2*(2*((b:ℝ)+2))^4) by positivity)
  obtain ⟨J,hJ⟩ := eventually_atTop.1 rate
  refine ⟨max 2 (2^(max 1 J)),?_⟩
  intro v hv t ht
  let j := Nat.log 2 (v+2)
  have jlo : max 1 J ≤ j := Nat.le_log_of_pow_le (by decide) (by omega)
  have posj : 1 ≤ j := by omega
  have hj := hJ j (by omega)
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)^4),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^j)] at hj
  have hbound : 2*((2*(b+2))^4*j^4) ≤ 2^j := by
    have eq : (2:ℝ)*(2*((b:ℝ)+2))^4*(j:ℝ)^4 ≤ (2:ℝ)^j := by
      calc
        _ ≤ 2*(2*((b:ℝ)+2))^4*((1/(2*(2*((b:ℝ)+2))^4))*(2:ℝ)^j) :=
          mul_le_mul_of_nonneg_left hj (by positivity)
        _ = _ := by field_simp
    rw [←mul_assoc]
    exact_mod_cast eq
  have hi : 2^j ≤ v+2 := Nat.pow_log_le_self _ (by omega)
  have ord : order b t ≤ (b+2)*j := by
    have lj : Nat.log 2 (t+2) ≤ j := Nat.log_mono_right (by omega)
    have bb := Nat.mul_le_mul_left b posj
    unfold order
    nlinarith only [lj,bb]
  have vs : 2 ≤ v := by omega
  calc
    _ ≤ (2*((b+2)*j))^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 ord) _
    _ = (2*(b+2))^4*j^4 := by ring
    _ ≤ _ := by omega

end Erdos734Moment

open Finset
namespace Erdos734Moment

theorem marked_cost {v n R : ℕ} (nv : 4 ≤ n) (cover : v ≤ R*n)
    (W : Finset (Fin v)) (card : W.card=3) :
    v.choose n ≤ (2*R)^3 *
      (((univ : Finset (Fin v)).powersetCard n).filter (fun S => W ⊆ S)).card := by
  have eq : ((univ : Finset (Fin v)).powersetCard n).filter (fun S => W ⊆ S) =
    ((univ : Finset (Fin v)).powersetCard (W.card+(n-3))).filter (fun S => S∩W=W) := by
    rw [card,show 3+(n-3)=n by omega]
    ext; simp only [mem_filter,inter_eq_right]
  rw [eq,Erdos734Sample.pattern_count W W (Subset.rfl) (n-3),card]
  have cmp : v ≤ (2*R)*(n+1-3) := by
    have h := Nat.mul_le_mul_left R (show n ≤ 2*(n+1-3) by omega)
    nlinarith only [cover,h]
  have h₁ : v.descFactorial 3 ≤ v^3 := Nat.descFactorial_le_pow _ _
  have h₂ : (n+1-3)^3 ≤ n.descFactorial 3 := Nat.pow_sub_le_descFactorial _ _
  have h₃ : v.descFactorial 3 ≤ (2*R)^3 * n.descFactorial 3 := calc
    _ ≤ _ := h₁
    _ ≤ ((2*R)*(n+1-3))^3 := Nat.pow_le_pow_left cmp _
    _ = _ := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at h₃
  have ratio : v.choose 3 ≤ (2*R)^3*n.choose 3 := by
    norm_num at h₃
    nlinarith only [h₃]
  apply Nat.le_of_mul_le_mul_right (c := n.choose 3) _ (Nat.choose_pos (by omega))
  calc
    _ = v.choose 3*(v-3).choose (n-3) := Nat.choose_mul (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ ratio
    _ = _ := by ring

theorem tuple_coverage {v h : ℕ} (T : Finset (Finset (Fin v))) (card : T.card=h)
    (size : ∀ B ∈ T, B.card^4 ≤ v^3) (ord : (2*h)^4 ≤ v) :
    2*(T.biUnion id).card ≤ v := by
  classical
  rcases T.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨B,hB,largest⟩ := T.exists_max_image Finset.card he
  have cover : (T.biUnion id).card ≤ h*B.card := calc
    _ ≤ ∑ C ∈ T, C.card := card_biUnion_le
    _ ≤ ∑ _C ∈ T, B.card := sum_le_sum largest
    _ = _ := by simp [card]
  have pow : ((2*h)*B.card)^4 ≤ v^4 := calc
    _ = (2*h)^4*B.card^4 := mul_pow ..
    _ ≤ v*v^3 := Nat.mul_le_mul ord (size B hB)
    _ = _ := by ring
  have le : (2*h)*B.card ≤ v := (pow_le_pow_iff_left₀ (by omega) (by omega) (by decide : 4≠0)).mp pow
  calc
    _ ≤ 2*(h*B.card) := Nat.mul_le_mul_left 2 cover
    _ = _ := (Nat.mul_assoc ..).symm
    _ ≤ _ := le

end Erdos734Moment

open Finset
namespace Erdos734Moment
open Erdos734Binomial

/-- A binomial moment of all small blocks is controlled by the sum of the
one-dimensional caps. The factorial from ordering distinct blocks cancels the
factorial in the Markov denominator. The division on the left is natural division. -/
theorem moment_tail {v n : ℕ} (hn₀ : 0 < n) (hn : n < v)
    {H : Finset (Finset (Fin v))} (design : H.IsPairwiseBalancedDesign)
    (F : Finset (Finset (Fin v))) (sub : F ⊆ H) (t h m : ℕ) (hm : h ≤ m)
    (span : ∀ T ∈ F.powersetCard h, 2*(T.biUnion id).card ≤ v)
    (w : ℕ → ℝ) (wn : ∀ s, 0 ≤ w s)
    (caps : ∀ B ∈ F, ∀ j ≤ min h B.card, j ≤ t →
      mass (B.card-min h B.card) (t-j) ((n:ℝ)/v) (1-(n:ℝ)/v) ≤ w B.card)
    (small : 2*(∑ B ∈ F, w B.card) ≤ (m+1-h:ℕ)) :
    let P := (univ : Finset (Fin v)).powersetCard n
    (((∑ T ∈ F.powersetCard h,
      (P.filter (fun S => ∀ B ∈ T, (B ∩ S).card=t)).card) / (m.choose h) : ℕ) : ℝ) ≤
        (v.choose n : ℝ) * 2 / 2^h := by
  classical
  dsimp only
  let P := (univ : Finset (Fin v)).powersetCard n
  let ct := fun T : Finset (Finset (Fin v)) => (P.filter (fun S => ∀ B ∈ T, (B∩S).card=t)).card
  let weight := fun B : Finset (Fin v) => w B.card
  let C := (v.choose n : ℝ)*2
  have cn : 0 ≤ C := by dsimp [C]; positivity
  have pos : 0 < (v.choose n:ℝ) := by exact_mod_cast Nat.choose_pos hn.le
  have joint (T) (hT : T ∈ F.powersetCard h) : (ct T : ℝ) ≤ C * ∏ B ∈ T, weight B := by
    obtain ⟨incl,card⟩ := mem_powersetCard.mp hT
    have j := tuple_bound hn₀ hn design T (incl.trans sub) (span T hT) t w wn (by
      rw [card]; exact fun B hB => caps B (incl hB))
    have := (div_le_iff₀ pos).mp j
    simpa [C,ct,P,weight,mul_comm,mul_assoc,mul_left_comm] using this
  have tot : ((∑ T ∈ F.powersetCard h, ct T : ℕ) : ℝ) ≤ C * es F weight h := by
    rw [Nat.cast_sum]; unfold es; rw [mul_sum]; exact sum_le_sum joint
  have slice := elementary_bound F weight (fun B _ => wn B.card) h
  have denom : (2:ℝ)^h * ((∑ B ∈ F, weight B)^h) ≤
      (h.factorial:ℝ)*(m.choose h:ℝ) := calc
    _ = (2*(∑ B ∈ F, weight B))^h := (mul_pow ..).symm
    _ ≤ ((m+1-h:ℕ):ℝ)^h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sum_nonneg fun B _ => wn B.card)) small _
    _ ≤ _ := by exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m h ▸ Nat.pow_sub_le_descFactorial m h)
  have mc : 0 < (m.choose h : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have fact : 0 < (h.factorial:ℝ) := by positivity
  change (((∑ T ∈ F.powersetCard h, ct T) / m.choose h : ℕ):ℝ) ≤ C / 2^h
  apply (Nat.cast_div_le (α:=ℝ)).trans
  apply (div_le_div_iff₀ mc (by positivity)).mpr
  apply le_of_mul_le_mul_left (a := (h.factorial:ℝ)) _ fact
  calc
    _ ≤ (h.factorial:ℝ)*(C * es F weight h * 2^h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tot (by positivity)) fact.le
    _ = C*(2^h*((h.factorial:ℝ)*es F weight h)) := by ring
    _ ≤ C* (2^h*((∑ B ∈ F, weight B)^h)) := by gcongr
    _ ≤ C*((h.factorial:ℝ)*(m.choose h:ℝ)) := mul_le_mul_of_nonneg_left denom cn
    _ = _ := by ring

end Erdos734Moment

open Finset
namespace Erdos734Moment
open Erdos734Binomial

/-- Scalar square-window smoothing. Inputs are just nonnegative integer counts indexed
by size. No designs, joint events, or probability spaces occur in this assertion. -/
def ScalarWindows : Prop :=
  ∀ A R b : ℕ, ∃ C V : ℕ, ∀ v n : ℕ, V ≤ v → 2*n ≤ v → v ≤ R*n →
    ∀ t ∈ Icc 2 n, ∃ w : ℕ → ℝ, (∀ s, 0 ≤ w s) ∧
      (∀ s ≤ v, s^4 ≤ v^3 → ∀ j ≤ min (order b t) s, j ≤ t →
        mass (s-min (order b t) s) (t-j) ((n:ℝ)/v) (1-(n:ℝ)/v) ≤ w s) ∧
      ∀ c : ℕ → ℕ, (∀ j : ℕ, (∑ s ∈ Ico (j^2) ((j+1)^2), c s)^2 ≤ A*v*(2*j+1)^2) →
        ∑ s ∈ range (v+1), (c s:ℝ)*w s ≤ C*(Nat.sqrt v:ℝ)

/-- The full finite sampling obligation of the published reduction follows from
one scalar estimate on shifted binomial masses in square windows. -/
theorem sampling_of_scalar (scalar : ScalarWindows) :
    OMA.R_Erdos734_erdos_734_R1_H2_R1.H2 := by
  classical
  intro A R
  let d := (2*R)^3
  let b := 8*d+1
  obtain ⟨C,V,scalar⟩ := scalar A R b
  obtain ⟨N,short⟩ := order_small b
  refine ⟨(2*C+1)^2,max V (max N (4*R+1)),?_⟩
  intro v n large lo hi H design windows W three
  have n4 : 4 ≤ n := by
    by_contra! hn
    have h := Nat.mul_le_mul_left R (show n ≤ 3 by omega)
    omega
  have npos : 0 < n := by omega
  have nv : n < v := by omega
  let P := (univ : Finset (Fin v)).powersetCard n
  let F := H.filter (fun B => B.card^4 ≤ v^3)
  let c := fun s => (F.filter (fun B => B.card=s)).card
  let m := (2*C+1)*Nat.sqrt v
  have win (j : ℕ) : (∑ s ∈ Ico (j^2) ((j+1)^2), c s)^2 ≤ A*v*(2*j+1)^2 := by
    have freq := sum_card_fiberwise_eq_card_filter F (Ico (j^2) ((j+1)^2)) Finset.card
    dsimp only [c]; rw [freq]
    apply le_trans _ (windows j)
    apply Nat.pow_le_pow_left
    apply card_le_card
    intro B hB
    obtain ⟨hf,hj⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨(mem_filter.mp hf).1,mem_Ico.mp hj⟩
  have ord (t) (ht : t ≤ n) : (2*order b t)^4 ≤ v := short v (by omega) t (by omega)
  have hsmall (t) (ht : t ≤ n) : order b t ≤ Nat.sqrt v := by
    apply Nat.le_sqrt'.mpr
    have a := ord t ht
    have le : (order b t)^2 ≤ (2*order b t)^4 := by
      by_cases z : order b t=0
      · simp [z]
      · have e := Nat.one_le_pow 2 (order b t) (by omega)
        nlinarith only [e, sq_nonneg ((order b t:ℤ)^2-1)]
    exact le.trans a
  have hm : Nat.sqrt v ≤ m := by
    dsimp [m]; nlinarith only [Nat.zero_le (C*Nat.sqrt v)]
  refine ⟨m,?_,order b,(fun t ht => (hsmall t (mem_Icc.mp ht).2).trans hm),?_⟩
  · dsimp [m]; rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.sqrt_le' v)
  let J := Icc 2 n
  let cost := fun t => (∑ T ∈ F.powersetCard (order b t),
    (P.filter (fun S => ∀ B ∈ T, (B∩S).card=t)).card)/(m.choose (order b t))
  have tail (t) (ht : t ∈ J) : (cost t:ℝ) ≤ (v.choose n:ℝ)*2/2^(order b t) := by
    obtain ⟨w,wn,caps,bound⟩ := scalar v n (by omega) lo hi t ht
    have hist : (∑ B ∈ F, w B.card) ≤ C*(Nat.sqrt v:ℝ) := by
      have maps (B : Finset (Fin v)) (_ : B ∈ F) : B.card ∈ range (v+1) :=
        mem_range.mpr (by have e := card_le_univ B; simp only [Fintype.card_fin] at e; omega)
      simpa only [← sum_fiberwise_of_maps_to' maps w, sum_const,nsmul_eq_mul,c] using bound c win
    have hb := hsmall t (mem_Icc.mp ht).2
    apply moment_tail npos nv design F (filter_subset ..) t (order b t) m (hb.trans hm)
    · intro T hT
      obtain ⟨incl,card⟩ := mem_powersetCard.mp hT
      exact tuple_coverage T card (fun B h => (mem_filter.mp (incl h)).2) (ord t (mem_Icc.mp ht).2)
    · exact wn
    · intro B hB
      exact caps B.card (by simpa using card_le_univ B) (mem_filter.mp hB).2
    · have reserve : 2*C*Nat.sqrt v ≤ m+1-order b t := by
        dsimp [m]; rw [add_mul,one_mul]; omega
      have r : (2:ℝ)*C*(Nat.sqrt v:ℝ) ≤ (m+1-order b t:ℕ) := by exact_mod_cast reserve
      exact (show 2*(∑ B ∈ F, w B.card) ≤ 2*C*(Nat.sqrt v:ℝ) by linarith only [hist]).trans r
  have sumBound : ((∑ t ∈ J, cost t : ℕ):ℝ) ≤ (v.choose n:ℝ)*(8/2^b) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ t ∈ J, (v.choose n:ℝ)*(2/2^(order b t)) := sum_le_sum (fun t ht => by simpa only [mul_div_assoc] using tail t ht)
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (tail_sum b n) (by positivity)
  let marked := (P.filter (fun S => W ⊆ S)).card
  have costMark : v.choose n ≤ d*marked := marked_cost n4 hi W three
  have mp : 0 < marked := by
    have := Nat.choose_pos nv.le
    by_contra! z; simp [Nat.eq_zero_of_le_zero z] at costMark; omega
  have powBig : 8*d < 2^b := by
    have h := Nat.lt_two_pow_self (n:=b)
    dsimp [b] at *; omega
  have fin : (v.choose n:ℝ)*(8/2^b) < (marked:ℝ) := by
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    have cm : (v.choose n:ℝ) ≤ (d:ℝ)*marked := by exact_mod_cast costMark
    have pb : (8:ℝ)*d < 2^b := by exact_mod_cast powBig
    have pp := mul_lt_mul_of_pos_right pb (show 0 < (marked:ℝ) by exact_mod_cast mp)
    linarith only [cm,pp]
  exact_mod_cast sumBound.trans_lt fin

end Erdos734Moment

/- Summing a shifted reciprocal-square cap over the square windows of a histogram. -/
open Finset
namespace Erdos734Kernel

noncomputable def decay (j l : ℕ) := (1:ℝ)/((Nat.dist j l:ℝ)+1)^2

theorem line_sum (v l : ℕ) : ∑ j ∈ range (v+1), decay j l ≤ 4 := by
  let T := range (v+1)
  let f := fun i : ℕ => (1:ℝ)/((i:ℝ)+1)
  have maps (j) (hj : j ∈ T) : Nat.dist j l ∈ range (v+l+1) := by
    have lj := mem_range.mp hj
    simp only [mem_range,Nat.dist]; omega
  have count (d : ℕ) : (T.filter (fun j => Nat.dist j l=d)).card ≤ 2 := by
    have sub : T.filter (fun j => Nat.dist j l=d) ⊆ {l-d,l+d} := by
      intro j hj
      have hh := (mem_filter.mp hj).2
      simp only [mem_insert,mem_singleton]
      rcases le_total j l with h|h
      · rw [Nat.dist_eq_sub_of_le h] at hh; omega
      · rw [Nat.dist_eq_sub_of_le_right h] at hh; omega
    exact (card_le_card sub).trans (card_le_two ..)
  change ∑ j ∈ T, (1:ℝ)/((Nat.dist j l:ℝ)+1)^2 ≤ 4
  rw [←sum_fiberwise_of_maps_to' maps (fun d => (1:ℝ)/((d:ℝ)+1)^2)]
  calc
    _ ≤ ∑ d ∈ range (v+l+1), 4*(f d-f (d+1)) := by
      apply sum_le_sum; intro d _
      rw [sum_const,nsmul_eq_mul]
      have hd : ((T.filter (fun j => Nat.dist j l=d)).card:ℝ) ≤ 2 := by exact_mod_cast count d
      apply (mul_le_mul_of_nonneg_right hd (by positivity)).trans
      dsimp [f]; push_cast; field_simp; nlinarith only [Nat.cast_nonneg (α:=ℝ) d]
    _ ≤ _ := by
      rw [←mul_sum,sum_range_sub']
      have h : 0 ≤ f (v+l+1) := by dsimp [f]; positivity
      have f0 : f 0=1 := by norm_num [f]
      rw [f0]; linarith

theorem weighted (A v D l : ℕ) (hv : 0 < v) (c : ℕ → ℕ)
    (windows : ∀ j : ℕ, (∑ s ∈ Ico (j^2) ((j+1)^2), c s)^2 ≤ A*v*(2*j+1)^2) :
    (∑ s ∈ range (v+1), (c s:ℝ)*((D:ℝ)*decay s.sqrt l/((s.sqrt:ℝ)+1))) ≤
      (16*(A+1)*D:ℕ)*(v.sqrt:ℝ) := by
  let T := range (v+1)
  let M := 2*(A+1)*v.sqrt
  let bin := fun j : ℕ => T.filter (fun s => s.sqrt=j)
  have mp := Nat.sqrt_pos.mpr hv
  have vcap : v ≤ (2*v.sqrt)^2 := (Nat.lt_succ_sqrt' v).le.trans (Nat.pow_le_pow_left (by omega) _)
  have rows (j : ℕ) : (∑ s ∈ bin j, c s) ≤ M*(2*j+1) := by
    have sub : bin j ⊆ Ico (j^2) ((j+1)^2) := by
      intro s hs
      exact mem_Ico.mpr (Nat.eq_sqrt'.mp (mem_filter.mp hs).2.symm)
    apply le_trans (sum_le_sum_of_subset sub)
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2≠0)).mp
    apply (windows j).trans
    have a : A ≤ (A+1)^2 := by nlinarith
    calc
      _ ≤ (A+1)^2*(2*v.sqrt)^2*(2*j+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul a vcap)
      _ = _ := by dsimp [M]; ring
  have maps (s) (hs : s ∈ T) : s.sqrt ∈ T := mem_range.mpr ((Nat.sqrt_le_self s).trans_lt (mem_range.mp hs))
  let w := fun j : ℕ => (D:ℝ)*decay j l/((j:ℝ)+1)
  change ∑ s ∈ T, (c s:ℝ)*w s.sqrt ≤ _
  rw [←sum_fiberwise_of_maps_to maps (fun s => (c s:ℝ)*w s.sqrt)]
  calc
    _ ≤ ∑ j ∈ T, ((2:ℝ)*M*D)*decay j l := by
      apply sum_le_sum; intro j _
      calc
        _ = ∑ s ∈ bin j, (c s:ℝ)*w j := sum_congr rfl (fun s hs => by rw [(mem_filter.mp hs).2])
        _ = ((∑ s ∈ bin j, c s:ℕ):ℝ)*w j := by rw [Nat.cast_sum,sum_mul]
        _ ≤ ((M:ℝ)*(2*j+1))*w j :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast rows j) (by dsimp [w,decay]; positivity)
        _ ≤ _ := by
          dsimp only [w]; rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
          have dj : 0 ≤ decay j l := by dsimp [decay]; positivity
          nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg D)) dj]
    _ = ((2:ℝ)*M*D)*∑ j ∈ T, decay j l := (mul_sum ..).symm
    _ ≤ ((2:ℝ)*M*D)*4 := mul_le_mul_of_nonneg_left (line_sum v l) (by positivity)
    _ = _ := by dsimp [M]; push_cast; ring

end Erdos734Kernel

open Finset
namespace Erdos734Kernel
open Erdos734Moment Erdos734Binomial

/-- One local estimate on a shifted binomial mass would discharge the full sampling
obligation. The center l may depend on v,n,t but must work for every original size s. -/
def LocalShape : Prop :=
  ∀ R b : ℕ, ∃ D V : ℕ, ∀ v n : ℕ, V ≤ v → 2*n ≤ v → v ≤ R*n →
    ∀ t ∈ Icc 2 n, ∃ l : ℕ, ∀ s ≤ v, s^4 ≤ v^3 →
      ∀ j ≤ min (order b t) s, j ≤ t →
        mass (s-min (order b t) s) (t-j) ((n:ℝ)/v) (1-(n:ℝ)/v) ≤
          D * decay s.sqrt l / ((s.sqrt:ℝ)+1)

theorem scalar_of_shape (shape : LocalShape) : ScalarWindows := by
  intro A R b
  obtain ⟨D,V,point⟩ := shape R b
  refine ⟨16*(A+1)*D,max 1 V,?_⟩
  intro v n hv lo hi t ht
  obtain ⟨l,cap⟩ := point v n (by omega) lo hi t ht
  refine ⟨fun s => D*decay s.sqrt l/((s.sqrt:ℝ)+1),?_,cap,?_⟩
  · intro s; dsimp [decay]; positivity
  · intro c h
    exact weighted A v D l (by omega) c h

theorem sampling_of_local_shape (shape : LocalShape) : OMA.R_Erdos734_erdos_734_R1_H2_R1.H2 :=
  sampling_of_scalar (scalar_of_shape shape)

end Erdos734Kernel

open Finset
namespace Erdos734Binomial

theorem normalized (n : ℕ) {p q : ℝ} (one : p+q=1) :
    ∑ k ∈ range (n+1), mass n k p q = 1 := by
  have eq := add_pow p q n
  rw [one,one_pow] at eq
  simpa only [mass,mul_comm,mul_left_comm,mul_assoc] using eq.symm

theorem size_bias (m k : ℕ) (p q : ℝ) :
    ((k:ℝ)+1)*mass (m+1) (k+1) p q = ((m:ℝ)+1)*p*mass m k p q := by
  have ea : ((m:ℝ)+1)*(m.choose k:ℝ) = ((m+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  unfold mass
  rw [show m+1-(k+1)=m-k by omega,pow_succ p]
  linear_combination -(p^k*p*q^(m-k))*ea

theorem expectation (m : ℕ) {p q : ℝ} (one : p+q=1) :
    ∑ k ∈ range (m+1), (k:ℝ)*mass m k p q = m*p := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_add,Nat.cast_one]
    simp_rw [size_bias,←mul_sum,normalized m one,mul_one]

theorem fact2 (m : ℕ) {p q : ℝ} (one : p+q=1) :
    ∑ k ∈ range (m+1), ((k:ℝ)-1)*k*mass m k p q = (m:ℝ)*((m:ℝ)-1)*p^2 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,zero_mul,add_zero,add_sub_cancel_right]
    have term (k : ℕ) : (k:ℝ)*(k+1)*mass (m+1) (k+1) p q =
        ((m:ℝ)+1)*p*((k:ℝ)*mass m k p q) := by
      rw [mul_assoc,size_bias]; ring
    simp_rw [term,←mul_sum,expectation m one]
    ring

theorem variance (m : ℕ) {p q : ℝ} (one : p+q=1) :
    ∑ k ∈ range (m+1), ((k:ℝ)-m*p)^2*mass m k p q = m*p*q := by
  have term (k : ℕ) : ((k:ℝ)-m*p)^2*mass m k p q =
        ((k:ℝ)-1)*k*mass m k p q + (1-2*m*p)*((k:ℝ)*mass m k p q) +
        ((m:ℝ)*p)^2*mass m k p q := by ring
  simp_rw [term,sum_add_distrib,←mul_sum,fact2 m one,expectation m one,normalized m one]
  linear_combination -(m:ℝ)*p*one

end Erdos734Binomial

open Finset
namespace Erdos734Binomial

theorem convolution (a b k : ℕ) (p q : ℝ) : mass (a+b) k p q =
    ∑ ij ∈ antidiagonal k, mass a ij.1 p q * mass b ij.2 p q := by
  unfold mass
  rw [Nat.add_choose_eq,Nat.cast_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hm
  have eq : i+j=k := mem_antidiagonal.mp hm
  dsimp only
  by_cases hi : i ≤ a <;> by_cases hj : j ≤ b
  · rw [←eq,show a+b-(i+j)=(a-i)+(b-j) by omega,pow_add,pow_add,Nat.cast_mul]; ring
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]

theorem marginal (m k : ℕ) (f : ℕ → ℝ) (nn : ∀ i, 0 ≤ f i) (off : ∀ i, m < i → f i=0) :
    (∑ ij ∈ antidiagonal k, f ij.1) ≤ ∑ i ∈ range (m+1), f i := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ i ∈ range (k+1) ∩ range (m+1), f i := by
      symm; apply sum_subset inter_subset_left
      intro x hx h
      exact off x (by by_contra! he; exact h (mem_inter.mpr ⟨hx,mem_range.mpr (by omega)⟩))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => nn i)

theorem marginal_right (m k : ℕ) (f : ℕ → ℝ) (nn : ∀ i, 0 ≤ f i) (off : ∀ i, m < i → f i=0) :
    (∑ ij ∈ antidiagonal k, f ij.2) ≤ ∑ i ∈ range (m+1), f i := by
  apply le_trans _ (marginal m k f nn off)
  apply le_of_eq
  have swap_mem (x : ℕ × ℕ) (hx : x ∈ antidiagonal k) : x.swap ∈ antidiagonal k :=
    mem_antidiagonal.mpr ((add_comm ..).trans (mem_antidiagonal.mp hx))
  exact sum_bij' (fun x _ => x.swap) (fun x _ => x.swap) swap_mem swap_mem
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Splitting the count into two independent counts converts uniform point-mass
bounds into a quadratic tail bound, using only their exact second moments. -/
theorem weighted_tail (a b k : ℕ) {p q L R : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (one : p+q=1)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (left : ∀ i, mass a i p q ≤ L)
    (right : ∀ i, mass b i p q ≤ R) :
    ((k:ℝ)-(a+b:ℕ)*p)^2 * mass (a+b) k p q ≤
      2*(R*((a:ℝ)*p*q) + L*((b:ℝ)*p*q)) := by
  let f := fun (m i : ℕ) => ((i:ℝ)-m*p)^2 * mass m i p q
  have nn (m i) : 0 ≤ f m i := mul_nonneg (sq_nonneg _) (mass_nonneg m i hp hq)
  have off (m i : ℕ) (hi : m < i) : f m i=0 := by simp [f,mass,Nat.choose_eq_zero_of_lt hi]
  have fst := marginal a k (f a) (nn a) (off a)
  have snd := marginal_right b k (f b) (nn b) (off b)
  rw [show (∑ i ∈ range (a+1), f a i) = a*p*q from variance a one] at fst
  rw [show (∑ i ∈ range (b+1), f b i) = b*p*q from variance b one] at snd
  rw [convolution,mul_sum]
  calc
    _ ≤ ∑ ij ∈ antidiagonal k, 2*(R*f a ij.1 + L*f b ij.2) := by
      apply sum_le_sum; rintro ⟨i,j⟩ hm
      have eq := mem_antidiagonal.mp hm
      dsimp only at eq ⊢
      rw [←eq]; push_cast
      have base := sq_nonneg (((i:ℝ)-a*p)-((j:ℝ)-b*p))
      have ab := mul_nonneg (mass_nonneg a i hp hq) (mass_nonneg b j hp hq)
      have h₁ := mul_le_mul_of_nonneg_right (right j) (nn a i)
      have h₂ := mul_le_mul_of_nonneg_right (left i) (nn b j)
      dsimp [f] at h₁ h₂ ⊢
      nlinarith only [mul_nonneg ab base,h₁,h₂]
    _ = 2*(R*(∑ ij ∈ antidiagonal k, f a ij.1)+L*(∑ ij ∈ antidiagonal k, f b ij.2)) := by
      rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
    _ ≤ _ := by gcongr

end Erdos734Binomial

open Finset
namespace Erdos734Binomial

/-- If both half-sums have point masses at most M, their convolution has a
reciprocal-quadratic profile with central height at most 3M/2. -/
theorem rational_profile (a b k : ℕ) {p q M : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (one : p+q=1) (hm : 0 ≤ M) (left : ∀ i, mass a i p q ≤ M) (right : ∀ i, mass b i p q ≤ M) :
    (1+((k:ℝ)-(a+b:ℕ)*p)^2/((a+b:ℕ)+1:ℝ))*mass (a+b) k p q ≤ 3*M/2 := by
  have lin := marginal a k (fun i => mass a i p q) (fun i => mass_nonneg a i hp hq)
    (fun i hi => by simp [mass,Nat.choose_eq_zero_of_lt hi])
  rw [normalized a one] at lin
  have peak : mass (a+b) k p q ≤ M := calc
    _ = _ := convolution a b k p q
    _ ≤ ∑ ij ∈ antidiagonal k, mass a ij.1 p q * M := by
      exact sum_le_sum (fun ij _ => mul_le_mul_of_nonneg_left (right ij.2) (mass_nonneg _ _ hp hq))
    _ = _ := (sum_mul ..).symm
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right lin hm
  have spread := weighted_tail a b k hp hq one hm hm left right
  have pq : p*q ≤ 1/4 := by nlinarith only [sq_nonneg (p-q),congrArg (fun x : ℝ => x^2) one]
  let v := (a:ℝ)+b
  have vm : 0 ≤ M*v := by dsimp [v]; positivity
  have coarse : ((k:ℝ)-v*p)^2*mass (a+b) k p q ≤ M*v/2 := by
    push_cast at spread
    dsimp [v] at *
    nlinarith only [spread,mul_le_mul_of_nonneg_left pq vm]
  have pos : 0 < v+1 := by dsimp [v]; positivity
  push_cast
  change (1+((k:ℝ)-v*p)^2/(v+1))*mass (a+b) k p q ≤ 3*M/2
  field_simp
  nlinarith only [coarse,mul_le_mul_of_nonneg_left peak pos.le,hm]

end Erdos734Binomial

namespace Erdos734Binomial
open Real

/-- For an interior count, the likelihood as a function of p is maximized at
the empirical fraction. This separates the scalar peak estimate from the sampling bias. -/
theorem empirical (m k : ℕ) (hk : 0 < k) (hkm : k < m) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (one : p+q=1) :
    mass m k p q ≤ mass m k ((k:ℝ)/m) (((m-k:ℕ):ℝ)/m) := by
  let l := m-k
  have ml : 0 < m := hk.trans hkm
  have kl : 0 < l := Nat.sub_pos_of_lt hkm
  have mpos : (0:ℝ) < m := by exact_mod_cast ml
  have kpos : (0:ℝ) < k := by exact_mod_cast hk
  have lpos : (0:ℝ) < l := by exact_mod_cast kl
  have split : (k:ℝ)+l=m := by exact_mod_cast (show k+l=m by dsimp [l]; omega)
  let P := (k:ℝ)/m
  let Q := (l:ℝ)/m
  have Ppos : 0 < P := div_pos kpos mpos
  have Qpos : 0 < Q := div_pos lpos mpos
  have unit (z : ℝ) (hz : 0 ≤ z) (s : ℕ) : z^s ≤ exp ((s:ℝ)*(z-1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hz (by linarith only [Real.add_one_le_exp (z-1)]) s
  have x := unit (p/P) (div_nonneg hp Ppos.le) k
  have y := unit (q/Q) (div_nonneg hq Qpos.le) l
  have eq : (k:ℝ)*(p/P-1)+(l:ℝ)*(q/Q-1)=0 := by
    dsimp [P,Q]; field_simp; nlinarith only [congrArg (fun z : ℝ => z*m) one,split]
  have ratio := mul_le_mul x y (pow_nonneg (div_nonneg hq Qpos.le) _) (Real.exp_pos _).le
  rw [←Real.exp_add,eq,Real.exp_zero,div_pow p P,div_pow q Q,div_mul_div_comm] at ratio
  have h := (div_le_iff₀ (mul_pos (pow_pos Ppos _) (pow_pos Qpos _))).mp ratio
  change (m.choose k:ℝ)*p^k*q^l ≤ (m.choose k:ℝ)*P^k*Q^l
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (m.choose k))

end Erdos734Binomial

open Real
namespace Erdos734Binomial

noncomputable def scale (m : ℕ) := Stirling.stirlingSeq m * √(2*(m:ℝ))

theorem scale_formula {n : ℕ} (h : 0 < n) :
    scale n = (n.factorial:ℝ)*(exp 1)^n/(n:ℝ)^n := by
  unfold scale Stirling.stirlingSeq
  have hp : (0:ℝ)< n := by exact_mod_cast h
  rw [div_pow]
  field_simp

theorem empirical_identity {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    mass (a+b) a ((a:ℝ)/((a+b:ℕ):ℝ)) ((b:ℝ)/((a+b:ℕ):ℝ)) * scale a * scale b = scale (a+b) := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have hq : (0:ℝ) < b := by exact_mod_cast hb
  have fac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [show a+b-a=b by omega] at fac
  have castfac : ((a+b).choose a:ℝ)*(a.factorial:ℝ)*(b.factorial:ℝ)=(a+b).factorial := by exact_mod_cast fac
  rw [scale_formula ha,scale_formula hb,scale_formula (by omega : 0 < a+b)]
  unfold mass
  rw [show a+b-a=b by omega,div_pow,div_pow,pow_add (exp 1),pow_add ((a+b:ℕ):ℝ)]
  field_simp
  exact castfac

/-- The empirical binomial mass is at most a constant times sqrt(m/(k(m-k))). -/
theorem stirling_envelope : ∃ K : ℝ, 0 < K ∧ ∀ a b : ℕ, 0 < a → 0 < b →
    ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p+q=1 →
      mass (a+b) a p q * √(a:ℝ) * √(b:ℝ) ≤ K * √((a+b:ℕ):ℝ) := by
  obtain ⟨c,hc,lower⟩ := Stirling.stirlingSeq'_bounded_by_pos_constant
  let d := Stirling.stirlingSeq 1
  have hd : 0 < d := Stirling.stirlingSeq'_pos 0
  refine ⟨d*√2/(c*c),by positivity,?_⟩
  intro a b ha hb p q hp hq sum
  have bounds (n : ℕ) (hn : 0 < n) : c*√(n:ℝ) ≤ scale n ∧ scale n ≤ d*√2*√(n:ℝ) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have up : Stirling.stirlingSeq (k+1) ≤ d := Stirling.stirlingSeq'_antitone (show 0 ≤ k by omega)
    have low := lower k
    rw [scale,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have r2 : (1:ℝ) ≤ √2 := by norm_num
    constructor
    · have hh : c ≤ Stirling.stirlingSeq (k+1)*√2 := by
        calc
          _ ≤ Stirling.stirlingSeq (k+1) := low
          _ = _ * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left r2 (hc.le.trans low)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg ((k+1:ℕ):ℝ))
    · rw [mul_assoc]; gcongr
  have em := empirical (a+b) a ha (by omega) hp hq sum
  rw [show a+b-a=b by omega] at em
  have prod : mass (a+b) a p q * (c*√(a:ℝ)) * (c*√(b:ℝ)) ≤ scale (a+b) := by
    rw [← empirical_identity ha hb]
    have non := (mass_nonneg (a+b) a hp hq).trans em
    exact mul_le_mul (mul_le_mul em (bounds a ha).1 (by positivity) non) (bounds b hb).1
      (by positivity) (mul_nonneg non ((show 0 ≤ c*√(a:ℝ) by positivity).trans (bounds a ha).1))
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hc hc)]
  nlinarith only [prod,(bounds (a+b) (by omega)).2]

end Erdos734Binomial

open Real Finset
namespace Erdos734Binomial

theorem mass_le_one (m k : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (one : p+q=1) :
    mass m k p q ≤ 1 := by
  by_cases h : k ≤ m
  · rw [←normalized m one]
    exact single_le_sum (fun i _ => mass_nonneg m i hp hq) (mem_range.mpr (by omega))
  · simp [mass,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem uniform_peak (B : ℝ) (hB : 1 ≤ B) : ∃ K : ℝ, 0 < K ∧ ∀ m k : ℕ, ∀ p q : ℝ,
    0 ≤ p → 0 ≤ q → p+q=1 → 1 ≤ B*p → 1 ≤ B*q →
    mass m k p q * √((m:ℝ)+1) ≤ K := by
  obtain ⟨D,hd,env⟩ := stirling_envelope
  let K := 1+2*B*D+4*B^2
  have bp : 0 < B := by linarith
  have kp : 1 ≤ K := by dsimp [K]; nlinarith only [mul_nonneg bp.le hd.le,sq_nonneg B]
  refine ⟨2*K,by positivity,?_⟩
  intro m k p q hp hq one lowP lowQ
  have prob := mass_nonneg m k hp hq
  have cap := mass_le_one m k hp hq one
  by_cases zero : m=0
  · simpa [zero] using (show mass m k p q ≤ 2*K by linarith)
  by_cases hk : k ≤ m
  swap
  · simp only [mass,Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),Nat.cast_zero,zero_mul]
    positivity
  let l := m-k
  have sum : k+l=m := by dsimp [l]; omega
  have realSum : (k:ℝ)+l=m := by exact_mod_cast sum
  have big : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have root := Real.sq_sqrt (show (0:ℝ) ≤ m by positivity)
  have amp : √((m:ℝ)+1) ≤ 2*√(m:ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [root,big]
  suffices bound : mass m k p q * √(m:ℝ) ≤ K by
    nlinarith only [bound,mul_le_mul_of_nonneg_left amp prob]
  by_cases core : (m:ℝ) ≤ 2*B*k ∧ (m:ℝ) ≤ 2*B*l
  · have kpos : 0 < k := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at core; exact zero core.1
    have lpos : 0 < l := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at core; exact zero core.2
    have e := env k l kpos lpos p q hp hq one
    rw [sum] at e
    have geom : (m:ℝ) ≤ 2*B*√(k:ℝ)*√(l:ℝ) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith only [mul_le_mul core.1 core.2 (Nat.cast_nonneg m) (show 0 ≤ 2*B*k by positivity)]
    have scaled := mul_le_mul_of_nonneg_left geom prob
    have fin : mass m k p q * √(m:ℝ) ≤ 2*B*D := by
      apply le_of_mul_le_mul_right (a:=√(m:ℝ)) _ (by positivity)
      nlinarith only [scaled,mul_le_mul_of_nonneg_left e (show 0 ≤ 2*B by positivity),
        congrArg (fun x : ℝ => mass m k p q * x) root]
    dsimp [K]; nlinarith only [fin,sq_nonneg B]
  · let err := (k:ℝ)-m*p
    have var : err^2 * mass m k p q ≤ m*p*q := by
      rw [←variance m one]
      exact single_le_sum (f := fun i : ℕ => ((i:ℝ)-m*p)^2 * mass m i p q)
        (fun i _ => mul_nonneg (sq_nonneg _) (mass_nonneg m i hp hq))
        (show k ∈ range (m+1) from mem_range.mpr (by omega))
    have vcap : m*p*q ≤ (m:ℝ) := by
      have h : p*q ≤ 1 := by nlinarith only [sq_nonneg (p-q),congrArg (fun x : ℝ => x^2) one]
      simpa only [mul_one,mul_assoc] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)
    have de : (m:ℝ)^2 ≤ (2*B)^2*err^2 := by
      by_cases h : (m:ℝ) ≤ 2*B*k
      · have neg : 2*B*l < m := lt_of_not_ge (fun h' => core ⟨h,h'⟩)
        have far : (m:ℝ) ≤ (2*B)*err := by
          dsimp [err]; nlinarith only [neg,mul_le_mul_of_nonneg_right lowQ (Nat.cast_nonneg m),
            congrArg (fun x : ℝ => B*m*x) one,congrArg (fun x : ℝ => B*x) realSum]
        simpa [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg m) far 2
      · have far : (m:ℝ) ≤ -(2*B)*err := by
          dsimp [err]; nlinarith only [lt_of_not_ge h,mul_le_mul_of_nonneg_right lowP (Nat.cast_nonneg m)]
        simpa [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg m) far 2
    have mc : mass m k p q * m ≤ 4*B^2 := by
      apply le_of_mul_le_mul_right (a:=(m:ℝ)) _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right de prob,
        mul_le_mul_of_nonneg_left (var.trans vcap) (sq_nonneg (2*B))]
    have sm := (Real.sqrt_le_self_iff.mpr (Or.inr big))
    dsimp [K]
    nlinarith only [mc,mul_le_mul_of_nonneg_left sm prob,mul_nonneg bp.le hd.le]

end Erdos734Binomial

open Real
namespace Erdos734Binomial

/-- Uniform pointwise bound for the full binomial, including its tails. -/
theorem density (B : ℝ) (hB : 1 ≤ B) : ∃ D : ℝ, 0 < D ∧ ∀ m k : ℕ, ∀ p q : ℝ,
    0 ≤ p → 0 ≤ q → p+q=1 → 1 ≤ B*p → 1 ≤ B*q →
    mass m k p q * √((m:ℝ)+1) * (1+((k:ℝ)-m*p)^2/((m:ℝ)+1)) ≤ D := by
  obtain ⟨K,hK,peak⟩ := uniform_peak B hB
  refine ⟨3*K,by positivity,?_⟩
  intro m k p q hp hq one hp' hq'
  let a := m/2
  let b := m-a
  have split : a+b=m := by dsimp [a,b]; omega
  have bound (u : ℕ) (hm : m≤2*u+1) (i : ℕ) : mass u i p q ≤ (2*K)/√((m:ℝ)+1) := by
    have h : (m:ℝ) ≤ 2*u+1 := by exact_mod_cast hm
    have sq : √((m:ℝ)+1) ≤ 2*√((u:ℝ)+1) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      linarith
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [peak u i p q hp hq one hp' hq',mul_le_mul_of_nonneg_left sq (mass_nonneg u i hp hq)]
  have row := rational_profile a b k hp hq one (show 0 ≤ 2*K/√((m:ℝ)+1) by positivity)
    (bound a (by dsimp [a]; omega)) (bound b (by dsimp [b,a]; omega))
  rw [split] at row
  have x := mul_le_mul_of_nonneg_right row (Real.sqrt_nonneg ((m:ℝ)+1))
  have r : 0 < √((m:ℝ)+1) := by positivity
  calc
    _ = (1+((k:ℝ)-m*p)^2/((m:ℝ)+1))*mass m k p q*√((m:ℝ)+1) := by ring
    _ ≤ _ := x
    _ = _ := by field_simp

end Erdos734Binomial

open Real
namespace Erdos734Binomial
open Erdos734Moment

/-- The exposed coordinates cost bounded multiples of a standard deviation. The
unexposed length remains comparable with the original length, including small s. -/
theorem shift_bounds (b : ℕ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ t s : ℕ, t ≤ s →
    let e := min (order b t) s
    (e:ℝ) ≤ L * √((s:ℝ)+1) ∧ √((s:ℝ)+1) ≤ L * √(((s-e:ℕ):ℝ)+1) := by
  obtain ⟨N,small⟩ := order_small b
  let L := N+2
  have l2 : 2 ≤ L := by dsimp [L]; omega
  have lpow : L ≤ L^2 := Nat.le_self_pow (by decide) _
  refine ⟨(L:ℝ),by exact_mod_cast (by omega : 1 ≤ L),?_⟩
  intro t s ts
  let h := order b t
  let e := min h s
  have es : e ≤ s := min_le_right ..
  have eh : e ≤ h := min_le_left ..
  have pair : e^2 ≤ L^2*(s+1) ∧ s+1 ≤ L^2*(s-e+1) := by
    by_cases large : N ≤ s
    · have size : (2*h)^4 ≤ s := small s large t ts
      have len := (Nat.le_self_pow (by decide : 4≠0) (2*h)).trans size
      have ee : e^2 ≤ s := calc
        _ ≤ (2*h)^2 := Nat.pow_le_pow_left (by omega) _
        _ ≤ ((2*h)^2)^2 := Nat.le_self_pow (by decide) _
        _ = (2*h)^4 := by ring
        _ ≤ _ := size
      exact ⟨ee.trans (by nlinarith only [Nat.mul_le_mul_right (s+1) (show 1 ≤ L^2 by omega)]),
        (show s+1 ≤ 2*(s-e+1) by omega).trans (Nat.mul_le_mul_right _ (by omega))⟩
    · have sl : s+1 ≤ L := by dsimp [L]; omega
      exact ⟨(Nat.pow_le_pow_left (show e ≤ L by omega) 2).trans
          (by nlinarith only [Nat.mul_le_mul_left (L^2) (show 1 ≤ s+1 by omega)]),
        (sl.trans lpow).trans (by nlinarith only [Nat.mul_le_mul_left (L^2) (show 1 ≤ s-e+1 by omega)])⟩
  change (e:ℝ) ≤ (L:ℝ)*√((s:ℝ)+1) ∧ √((s:ℝ)+1) ≤ (L:ℝ)*√(((s-e:ℕ):ℝ)+1)
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast pair.1
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact_mod_cast pair.2

end Erdos734Binomial

open Real
namespace Erdos734Kernel

/-- Transfer a quadratic displacement profile to windows in sqrt(s).
The numerator shift j ranges over the exposed coordinates. -/
theorem transfer {s t e j : ℕ} (es : e ≤ s) (je : j ≤ e) (jt : j ≤ t)
    {p B L : ℝ} (hp : 0 < p) (p1 : p ≤ 1) (bp : 1 ≤ B*p) (b1 : 1 ≤ B) (l1 : 1 ≤ L)
    (expose : (e:ℝ) ≤ L*√((s:ℝ)+1)) (length : √((s:ℝ)+1) ≤ L*√(((s-e:ℕ):ℝ)+1)) :
    let m := s-e
    let k := t-j
    let l := ⌊√((t:ℝ)/p+1)⌋₊
    ((s.sqrt:ℝ)+1)*((Nat.dist s.sqrt l:ℝ)+1)^2 ≤
      (4*L*(B*(L+1)+2)^2) * √((m:ℝ)+1) * (1+((k:ℝ)-m*p)^2/((m:ℝ)+1)) := by
  let m := s-e
  let k := t-j
  let x := √((s:ℝ)+1)
  let y := √((t:ℝ)/p+1)
  let z := √((m:ℝ)+1)
  let l := ⌊y⌋₊
  let i := s.sqrt
  let δ := (k:ℝ)-m*p
  let a := |δ| / z
  let C := B*(L+1)+2
  have x1 : 1 ≤ x := by dsimp [x]; exact (Real.one_le_sqrt.mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) s]))
  have xp : 0 < x := by linarith
  have zp : 0 < z := by dsimp [z]; positivity
  have yn : 0 ≤ y := Real.sqrt_nonneg _
  have Bn : 0 ≤ B := by linarith
  have Ln : 0 ≤ L := by linarith
  have Cn : 0 ≤ C := by dsimp [C]; positivity
  have xn : x^2=(s:ℝ)+1 := Real.sq_sqrt (by positivity)
  have ysq : y^2=(t:ℝ)/p+1 := Real.sq_sqrt (by positivity)
  have zn : z^2=(m:ℝ)+1 := Real.sq_sqrt (by positivity)
  have zx : z ≤ x := by dsimp [z,x]; gcongr; exact_mod_cast (Nat.sub_le s e)
  have an : 0 ≤ a := div_nonneg (abs_nonneg _) zp.le
  have diff : p*(x^2-y^2) = -δ+(p*e-j) := by
    rw [xn,ysq]
    dsimp [δ,k,m]
    rw [Nat.cast_sub jt,Nat.cast_sub es]
    field_simp; ring
  have adj : |p*(e:ℝ)-j| ≤ e := by
    have jr : (j:ℝ) ≤ e := by exact_mod_cast je
    apply abs_le.mpr
    constructor <;> nlinarith only [jr,Nat.cast_nonneg (α:=ℝ) j,mul_nonneg hp.le (Nat.cast_nonneg e),
      mul_le_mul_of_nonneg_right p1 (Nat.cast_nonneg e)]
  have dis : p*|x-y| * x ≤ |δ| + e := calc
    _ ≤ p*|x-y| * (x+y) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = |p*(x^2-y^2)| := by rw [sq_sub_sq,abs_mul,abs_mul,abs_of_nonneg hp.le,abs_of_nonneg (show 0 ≤ x+y by linarith)]; ring
    _ = _ := congrArg abs diff
    _ ≤ |δ| + e := (abs_add_le ..).trans (add_le_add (by rw [abs_neg]) adj)
  have eBound : |x-y| ≤ B*(a+L) := by
    apply le_of_mul_le_mul_right (a:=x) _ xp
    calc
      _ ≤ B*(p*|x-y| * x) := by nlinarith only [mul_le_mul_of_nonneg_right bp (mul_nonneg (abs_nonneg (x-y)) xp.le)]
      _ ≤ B*(|δ| + e) := mul_le_mul_of_nonneg_left dis Bn
      _ ≤ B*(a*x+L*x) := by
        apply mul_le_mul_of_nonneg_left _ Bn
        apply add_le_add _ expose
        calc
          _ = a*z := (div_mul_cancel₀ _ zp.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left zx an
      _ = _ := by ring
  have ix : (i:ℝ) ≤ x := by
    apply (sq_le_sq₀ (by positivity) xp.le).mp
    rw [xn]
    have h : (i:ℝ)^2 ≤ s := by exact_mod_cast Nat.sqrt_le' s
    linarith
  have xi : x ≤ i+1 := by
    apply (sq_le_sq₀ xp.le (by positivity)).mp
    rw [xn]
    exact_mod_cast (show s+1 ≤ (i+1)^2 from Nat.lt_succ_sqrt' s)
  have ly : (l:ℝ) ≤ y := Nat.floor_le yn
  have yl : y ≤ l+1 := (Nat.lt_floor_add_one y).le
  have metric : (Nat.dist i l:ℝ) ≤ |x-y| + 1 := by
    rcases le_total i l with h|h
    · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
      linarith only [ly,xi,neg_le_abs (x-y)]
    · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h]
      linarith only [ix,yl,le_abs_self (x-y)]
  have d1 : (Nat.dist i l:ℝ)+1 ≤ C*(a+1) := by
    dsimp only [C]
    nlinarith only [metric,eBound,mul_nonneg (mul_nonneg Bn Ln) an,an,Bn]
  have rad : ((Nat.dist i l:ℝ)+1)^2 ≤ (2*C^2)*(1+a^2) := by
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ (Nat.dist i l:ℝ)+1) d1 2
    nlinarith only [sq,mul_nonneg (sq_nonneg C) (sq_nonneg (a-1))]
  have dim : (i:ℝ)+1 ≤ 2*L*z := by change x ≤ L*z at length; linarith only [ix,x1,length]
  have amp : a^2 = δ^2/((m:ℝ)+1) := by dsimp [a]; rw [div_pow,sq_abs,zn]
  change ((i:ℝ)+1)*((Nat.dist i l:ℝ)+1)^2 ≤ (4*L*C^2)*z*(1+δ^2/((m:ℝ)+1))
  rw [←amp]
  calc
    _ ≤ (2*L*z)*((2*C^2)*(1+a^2)) := mul_le_mul dim rad (sq_nonneg _) (by positivity)
    _ = _ := by ring

end Erdos734Kernel

open Finset Real
namespace Erdos734Kernel
open Erdos734Binomial Erdos734Moment

/-- The shifted-binomial estimate in the square-root coordinate, with an explicit
reciprocal-square dependence on distance from one central window. -/
theorem local_shape : LocalShape := by
  intro R b
  let B : ℝ := 2*((R:ℝ)+1)
  have b2 : 2 ≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α:=ℝ) R]
  obtain ⟨K,kpos,dens⟩ := density B (by linarith)
  obtain ⟨L,l1,shift⟩ := shift_bounds b
  let C := 4*L*(B*(L+1)+2)^2
  have cn : 0 ≤ C := by dsimp [C]; positivity
  let D := ⌈C*K⌉₊
  refine ⟨D,1,?_⟩
  intro v n hv lo hi t ht
  have tn := (mem_Icc.mp ht).2
  have npos : 0 < n := by have := (mem_Icc.mp ht).1; omega
  let p := (n:ℝ)/v
  let q := 1-p
  have vp : (0:ℝ) < v := by exact_mod_cast hv
  have hp : 0 < p := div_pos (by exact_mod_cast npos) vp
  have phalf : p ≤ 1/2 := by
    apply (div_le_div_iff₀ vp (by norm_num)).mpr
    have h : (2:ℝ)*n ≤ v := by exact_mod_cast lo
    linarith
  have qhalf : 1/2 ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := by linarith
  have one : p+q=1 := by dsimp [q]; ring
  have bp : 1 ≤ B*p := by
    dsimp [p]; rw [←mul_div_assoc,le_div_iff₀ vp]
    have h : (v:ℝ) ≤ R*n := by exact_mod_cast hi
    dsimp [B]; nlinarith only [h,Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) v]
  have bq : 1 ≤ B*q := by
    have h := mul_le_mul b2 qhalf (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 0 ≤ B)
    linarith
  let l := ⌊√((t:ℝ)/p+1)⌋₊
  refine ⟨l,?_⟩
  intro s _ _ j je jt
  let e := min (order b t) s
  let m := s-e
  let k := t-j
  let i := s.sqrt
  have es : e ≤ s := min_le_right ..
  change mass m k p q ≤ (D:ℝ)*decay i l/((i:ℝ)+1)
  by_cases ts : t ≤ s
  swap
  · have mk : m < k := by dsimp [m,k,e]; omega
    simp only [mass,Nat.choose_eq_zero_of_lt mk,Nat.cast_zero,zero_mul]
    dsimp [decay]; positivity
  obtain ⟨expo,len⟩ := shift t s ts
  have geom := transfer es je jt hp (by linarith) bp (by linarith) l1 expo len
  change ((i:ℝ)+1)*((Nat.dist i l:ℝ)+1)^2 ≤
    C*√((m:ℝ)+1)*(1+((k:ℝ)-m*p)^2/((m:ℝ)+1)) at geom
  have point := dens m k p q hp.le hq one bp bq
  have md : mass m k p q * (((i:ℝ)+1)*((Nat.dist i l:ℝ)+1)^2) ≤ (D:ℝ) := calc
    _ ≤ mass m k p q * (C*√((m:ℝ)+1)*(1+((k:ℝ)-m*p)^2/((m:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left geom (mass_nonneg m k hp.le hq)
    _ = C*(mass m k p q * √((m:ℝ)+1)*(1+((k:ℝ)-m*p)^2/((m:ℝ)+1))) := by ring
    _ ≤ C*K := mul_le_mul_of_nonneg_left point cn
    _ ≤ _ := Nat.le_ceil _
  unfold decay
  rw [le_div_iff₀ (by positivity),mul_one_div,le_div_iff₀ (by positivity)]
  simpa only [mul_assoc] using md

end Erdos734Kernel

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R1_H2_R1.H2 :=
  Erdos734Kernel.sampling_of_local_shape Erdos734Kernel.local_shape
