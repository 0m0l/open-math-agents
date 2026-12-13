import OMAReductions.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1

/-! Remove the planar components in the Guth–Katz surface incidence bound. The double count handles arbitrary transverse lines as well as lines lying in the planes. -/

namespace OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1_H2_R1

open OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1
open Finset
open scoped Classical

private theorem point_budget {k m b : ℕ} (hk : 3 ≤ k) (hr : k ≤ m+b) :
    k*k ≤ 8*(m*m-m) + 2*k*b := by
  by_cases h : k ≤ 2*m
  · have hm : 2 ≤ m := by omega
    have hsq := Nat.mul_le_mul_left m hm
    calc k*k ≤ (2*m)*(2*m) := Nat.mul_le_mul h h
         _ = 4*(m*m) := by ring
         _ ≤ _ := by omega
  · have hb : k ≤ 2*b := by omega
    calc k*k ≤ k*(2*b) := Nat.mul_le_mul_left k hb
         _ = 2*k*b := by ring
         _ ≤ _ := Nat.le_add_left _ _

/-- A single plane. Pairs of distinct contained lines meet at most once, and a transverse
line meets the plane at most once. The estimate separates the two charges. -/
theorem one_plane {α : Type*} (A : Set α) (S : Finset α) (L : Finset (Set α)) (k : ℕ)
    (hk : 3 ≤ k) (hS : ∀ x ∈ S, x ∈ A)
    (rich : ∀ x ∈ S, k ≤ (L.filter (fun l => x ∈ l)).card)
    (separate : ∀ l ∈ L, ∀ m ∈ L, l ≠ m → (l ∩ m).Subsingleton)
    (cross : ∀ l ∈ L, ¬ l ⊆ A → (l ∩ A).Subsingleton) :
    k*k*S.card ≤ 8*(L.filter (· ⊆ A)).card^2 + 2*k*L.card := by
  classical
  let V := L.filter (· ⊆ A)
  let W := L.filter (fun l => ¬l ⊆ A)
  let I (x : α) := V.filter (fun l => x ∈ l)
  let J (x : α) := W.filter (fun l => x ∈ l)
  have cover (x : α) : (L.filter (fun l => x ∈ l)).card = (I x).card+(J x).card := by
    have hu : I x ∪ J x = L.filter (fun l => x ∈ l) := by
      ext l
      simp only [V,W,I,J,mem_union,mem_filter]
      tauto
    have hd : Disjoint (I x) (J x) := by
      refine disjoint_left.mpr fun l hi hj => ?_
      exact (mem_filter.mp (mem_filter.mp hj).1).2 (mem_filter.mp (mem_filter.mp hi).1).2
    rw [←hu,card_union_of_disjoint hd]
  have hinside : ∑ x ∈ S, ((I x).card*(I x).card-(I x).card) ≤ V.card^2 := by
    have pairs (x : α) : (I x).offDiag = V.offDiag.filter (fun p => x∈p.1 ∧ x∈p.2) := by
      ext p
      simp only [I,mem_offDiag,mem_filter]
      tauto
    calc
      ∑ x ∈ S, ((I x).card*(I x).card-(I x).card) =
          ∑ x ∈ S, (V.offDiag.filter (fun p => x∈p.1 ∧ x∈p.2)).card := by
            apply sum_congr rfl; intro x _; rw [←offDiag_card,pairs]
      _ = ∑ p ∈ V.offDiag, (S.filter (fun x => x∈p.1 ∧ x∈p.2)).card := by
           simp_rw [card_filter]; exact sum_comm
      _ ≤ ∑ _p ∈ V.offDiag, 1 := by
           apply sum_le_sum; intro p hp
           obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hp
           apply card_le_one.mpr
           intro x hx y hy
           exact separate _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1 hn
             (mem_filter.mp hx).2 (mem_filter.mp hy).2
      _ ≤ V.card^2 := by simp [offDiag_card,pow_two]
  have houtside : ∑ x ∈ S, (J x).card ≤ L.card := by
    calc ∑ x ∈ S, (J x).card = ∑ l ∈ W, (S.filter (fun x => x ∈ l)).card := by
           simp_rw [J,card_filter]; exact sum_comm
         _ ≤ ∑ _l ∈ W, 1 := by
           apply sum_le_sum; intro l hl
           obtain ⟨hL,hn⟩ := mem_filter.mp hl
           apply card_le_one.mpr
           intro x hx y hy
           apply cross _ hL hn
           · exact ⟨(mem_filter.mp hx).2,hS _ (mem_filter.mp hx).1⟩
           · exact ⟨(mem_filter.mp hy).2,hS _ (mem_filter.mp hy).1⟩
         _ ≤ L.card := by simpa [W] using card_filter_le L (fun l => ¬l ⊆ A)
  calc k*k*S.card = ∑ _x ∈ S, k*k := by simp [Nat.mul_comm]
       _ ≤ ∑ x ∈ S, (8*((I x).card*(I x).card-(I x).card) + 2*k*(J x).card) := by
         apply sum_le_sum
         intro x hx
         exact point_budget hk ((cover x) ▸ rich x hx)
       _ = 8*(∑ x ∈ S, ((I x).card*(I x).card-(I x).card)) + 2*k*(∑ x ∈ S, (J x).card) := by
         simp [mul_sum,sum_add_distrib]
       _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left 8 hinside) (Nat.mul_le_mul_left _ houtside)


/-- Sum the one-plane estimates over a cover. Duplicated incidences across planes can only
increase the right side. No assumption requires that every line be supported on one plane. -/
theorem plane_union {α : Type*} (planes : Finset (Set α)) (S : Finset α) (L : Finset (Set α))
    (k N : ℕ) (hk : 3 ≤ k) (hD : planes.card * k ≤ N)
    (size : L.card ≤ N^2) (cover : ∀ x ∈ S, ∃ A ∈ planes, x ∈ A)
    (rich : ∀ x ∈ S, k ≤ (L.filter (fun l => x ∈ l)).card)
    (inplane : ∀ A ∈ planes, (L.filter (· ⊆ A)).card ≤ N)
    (separate : ∀ l ∈ L, ∀ m ∈ L, l ≠ m → (l ∩ m).Subsingleton)
    (cross : ∀ A ∈ planes, ∀ l ∈ L, ¬l ⊆ A → (l ∩ A).Subsingleton) :
    k^2*S.card ≤ 10*N^3 := by
  classical
  let T (A : Set α) := S.filter (· ∈ A)
  have sub : S ⊆ planes.biUnion T := by
    intro x hx
    obtain ⟨A,hA,hin⟩ := cover x hx
    exact mem_biUnion.mpr ⟨A,hA,mem_filter.mpr ⟨hx,hin⟩⟩
  have hS : S.card ≤ ∑ A ∈ planes, (T A).card := (card_le_card sub).trans card_biUnion_le
  have hplain : planes.card ≤ N := by
    calc planes.card = planes.card*1 := by simp
         _ ≤ planes.card*k := Nat.mul_le_mul_left _ (by omega)
         _ ≤ N := hD
  calc k^2*S.card ≤ k^2*(∑ A ∈ planes, (T A).card) := Nat.mul_le_mul_left _ hS
       _ = ∑ A ∈ planes, k^2*(T A).card := by rw [mul_sum]
       _ ≤ ∑ _A ∈ planes, (8*N^2 + 2*k*N^2) := by
         apply sum_le_sum; intro A hA
         rw [pow_two k]
         refine (one_plane A (T A) L k hk (fun _ hx => (mem_filter.mp hx).2)
           (fun _ hx => rich _ (mem_filter.mp hx).1) separate (cross A hA)).trans ?_
         exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (inplane A hA) 2))
           (Nat.mul_le_mul_left _ size)
       _ = 8*N^2*planes.card + 2*N^2*(planes.card*k) := by simp; ring
       _ ≤ 8*N^2*N + 2*N^2*N := Nat.add_le_add (Nat.mul_le_mul_left _ hplain)
           (Nat.mul_le_mul_left _ hD)
       _ = 10*N^3 := by ring

/-- For a parametrized real affine line, two distinct points on a plane force containment. -/
theorem line_crosses_plane_once {L : Set (Fin 3 → ℝ)}
    (hL : ∃ p d : Fin 3 → ℝ, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d})
    (a b c h : ℝ) (A : Set (Fin 3 → ℝ))
    (hA : A = {x | a*x 0 + b*x 1 + c*x 2 + h = 0}) (hn : ¬L ⊆ A) :
    (L ∩ A).Subsingleton := by
  obtain ⟨p,d,_,rfl⟩ := hL
  let f (x : Fin 3 → ℝ) := a*x 0 + b*x 1 + c*x 2 + h
  let s := a*d 0 + b*d 1 + c*d 2
  have eq (t : ℝ) : f (p+t • d) = f p+t*s := by simp [f,s]; ring
  rintro x ⟨⟨t,rfl⟩,hx⟩ y ⟨⟨u,rfl⟩,hy⟩
  by_cases ht : t=u
  · simp [ht]
  · exfalso
    apply hn
    rw [hA] at hx hy ⊢
    change f (p+t • d) = 0 at hx
    change f (p+u • d) = 0 at hy
    rw [eq] at hx hy
    have hs : s=0 := by
      apply (mul_eq_zero.mp (show (t-u)*s=0 by linear_combination hx-hy)).resolve_left
      exact sub_ne_zero.mpr ht
    rintro _ ⟨w,rfl⟩
    change f (p+w • d) = 0
    rw [eq,hs]
    simpa [hs] using hx


/-- Remove the distinct real affine-plane components of a polynomial surface. Every
supported line that leaves their union lies in the residual surface. -/
def H1 : Prop :=
  ∀ (D : ℕ) (P : MvPolynomial (Fin 3) ℝ), P ≠ 0 → P.totalDegree ≤ D →
    ∃ (planes : Finset (Set (Fin 3 → ℝ))) (Q : MvPolynomial (Fin 3) ℝ),
      planes.card ≤ D ∧
      (∀ A ∈ planes, ∃ a b c h : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
        A = {x | a*x 0+b*x 1+c*x 2+h=0}) ∧ Q ≠ 0 ∧ Q.totalDegree ≤ D ∧
      (∀ a b c h : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
        ∃ x : Fin 3 → ℝ, a*x 0+b*x 1+c*x 2+h=0 ∧ MvPolynomial.eval x Q ≠ 0) ∧
      (∀ L : Set (Fin 3 → ℝ), (∃ p d : Fin 3 → ℝ, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x=p+t • d}) →
        (∀ x ∈ L, MvPolynomial.eval x P=0) →
        (∃ A ∈ planes, L ⊆ A) ∨ ∀ x ∈ L, MvPolynomial.eval x Q=0)

/-- The remaining incidence assertion only concerns polynomials whose zero set contains
no entire real affine plane. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N k D : ℕ) (Q : MvPolynomial (Fin 3) ℝ) (L : Finset (Set (Fin 3 → ℝ))),
    3 ≤ k → k ≤ N → 1 ≤ D → D*k ≤ N → Q ≠ 0 → Q.totalDegree ≤ D →
    (∀ a b c h : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∃ x : Fin 3 → ℝ, a*x 0+b*x 1+c*x 2+h=0 ∧ MvPolynomial.eval x Q ≠ 0) →
    L.card ≤ N^2 →
    (∀ l ∈ L, ∃ p d : Fin 3 → ℝ, d ≠ 0 ∧ l = {x | ∃ t : ℝ, x=p+t • d}) →
    (∀ l ∈ L, ∀ x ∈ l, MvPolynomial.eval x Q=0) →
    (∀ a b c h : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      {l | l ∈ L ∧ l ⊆ {x : Fin 3 → ℝ | a*x 0+b*x 1+c*x 2+h=0}}.ncard ≤ N) →
    ({x : Fin 3 → ℝ | k ≤ {l | l ∈ L ∧ x ∈ l}.ncard}.ncard : ℝ) ≤ C*(N:ℝ)^3/(k:ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1.H2 := by
  classical
  intro decomposition residual
  obtain ⟨C,hC,hres⟩ := residual
  refine ⟨10+C,by positivity,?_⟩
  intro N k D P L hk hkN hD hDk nz deg size lines onP planeBound
  obtain ⟨planes,Q,hpc,shape,nonzero,degree,noplane,classify⟩ := decomposition D P nz deg
  let F := L.filter (fun l => ∀ x ∈ l, MvPolynomial.eval x Q=0)
  let R (F : Finset (Set (Fin 3 → ℝ))) : Set (Fin 3 → ℝ) := {x | k ≤ {l | l∈F ∧ x∈l}.ncard}
  have hLfin : (R L).Finite := rich_points_finite k (by omega) L lines
  have hFfin : (R F).Finite := rich_points_finite k (by omega) F
    (fun _ hl => lines _ (mem_filter.mp hl).1)
  let S := hLfin.toFinset
  let U := S.filter (fun x => ∃ A ∈ planes, x ∈ A)
  let V := S.filter (fun x => ¬ ∃ A ∈ planes, x ∈ A)
  have hSplit : S.card = U.card + V.card := by
    have hu : U ∪ V = S := by
      ext x
      constructor
      · intro hx
        rcases mem_union.mp hx with hu | hv
        · exact (mem_filter.mp hu).1
        · exact (mem_filter.mp hv).1
      · intro hx
        by_cases h : ∃ A ∈ planes, x ∈ A
        · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩ : x∈U)
        · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩ : x∈V)
    have hd : Disjoint U V := disjoint_left.mpr (fun _ hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2)
    rw [← card_union_of_disjoint hd, hu]
  have rich_as_filter (F : Finset (Set (Fin 3 → ℝ))) (x : Fin 3 → ℝ) :
      {l | l∈F ∧ x∈l}.ncard = (F.filter (fun l => x∈l)).card := by
    have he : {l | l∈F ∧ x∈l} = (F.filter (fun l => x∈l) : Set _) := by ext; simp
    rw [he,Set.ncard_coe_finset]
  have hPlane : k^2*U.card ≤ 10*N^3 := by
    apply plane_union planes U L k N hk ((Nat.mul_le_mul_right k hpc).trans hDk) size
    · exact fun _ hx => (mem_filter.mp hx).2
    · intro x hx
      have hx' : x ∈ R L := hLfin.mem_toFinset.mp (mem_filter.mp hx).1
      change k ≤ {l | l ∈ L ∧ x ∈ l}.ncard at hx'
      rwa [rich_as_filter] at hx'
    · intro A hA
      obtain ⟨a,b,c,h,hn,rfl⟩ := shape _ hA
      have he : {l | l∈L ∧ l ⊆ {x : Fin 3 → ℝ | a*x 0+b*x 1+c*x 2+h=0}} =
          (L.filter (· ⊆ {x : Fin 3 → ℝ | a*x 0+b*x 1+c*x 2+h=0}) : Set _) := by ext; simp
      have := planeBound a b c h hn
      rwa [he,Set.ncard_coe_finset] at this
    · exact fun _ hl _ hm hn => distinct_lines_inter_subsingleton (lines _ hl) (lines _ hm) hn
    · intro A hA l hl hn
      obtain ⟨a,b,c,h,_,he⟩ := shape _ hA
      exact line_crosses_plane_once (lines _ hl) a b c h A he hn
  have hs : F ⊆ L := filter_subset .. 
  have hres' : ((R F).ncard : ℝ) ≤ C*(N:ℝ)^3/(k:ℝ)^2 := by
    apply hres N k D Q F hk hkN hD hDk nonzero degree noplane ((card_le_card hs).trans size)
       (fun _ hl => lines _ (hs hl)) (fun _ hl => (mem_filter.mp hl).2)
    intro a b c h hn
    refine (Set.ncard_le_ncard ?_ ?_).trans (planeBound a b c h hn)
    · exact fun _ ⟨hl,ha⟩ => ⟨hs hl,ha⟩
    · exact L.finite_toSet.subset (fun _ h => h.1)
  have hV : V.card ≤ (R F).ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ hFfin
    intro x hx
    have ⟨hxS,hxOut⟩ := mem_filter.mp (show x∈V from hx)
    have hxR := hLfin.mem_toFinset.mp hxS
    have he : {l | l ∈ L ∧ x ∈ l} = {l | l ∈ F ∧ x ∈ l} := by
      ext l
      constructor
      · rintro ⟨hl,hx⟩
        rcases classify l (lines _ hl) (onP _ hl) with ⟨A,hA,hsub⟩ | hon
        · exact False.elim (hxOut ⟨A,hA,hsub hx⟩)
        · exact ⟨mem_filter.mpr ⟨hl,hon⟩,hx⟩
      · exact fun h => ⟨hs h.1,h.2⟩
    change k ≤ {l | l ∈ L ∧ x∈l}.ncard at hxR
    change k ≤ {l | l ∈ F ∧ x∈l}.ncard
    rwa [← he]
  have hpos : (0 : ℝ) < (k:ℝ)^2 := pow_pos (Nat.cast_pos.mpr (by omega : 0 < k)) 2
  have hU : (U.card : ℝ) ≤ 10*(N:ℝ)^3/(k:ℝ)^2 := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    exact_mod_cast hPlane
  have hV' : (V.card : ℝ) ≤ C*(N:ℝ)^3/(k:ℝ)^2 :=
    (by exact_mod_cast hV : (V.card : ℝ) ≤ ((R F).ncard : ℝ)).trans hres'
  change ((R L).ncard : ℝ) ≤ _
  rw [Set.ncard_eq_toFinset_card (R L) hLfin]
  change (S.card : ℝ) ≤ _
  rw [hSplit,Nat.cast_add]
  calc (U.card : ℝ) + V.card ≤ 10*(N:ℝ)^3/(k:ℝ)^2 + C*(N:ℝ)^3/(k:ℝ)^2 :=
         add_le_add hU hV'
       _ = _ := by ring

end OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1_H2_R1
