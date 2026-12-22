import OMAReductions.R_Erdos28_erdos_28_R1_H1_R1

/-!
A minimal cover has a private sum for each of its elements. A private sum
can certify at most two elements. Thus it suffices to control the number
of sums with at most two ordered representations beyond a fixed initial
collision. The collision is supplied by the smaller cap, even after
minimizing the cover.
-/

open AdditiveCombinatorics

namespace OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1

/-- Deleting an indispensable summand destroys a sum with at most two
ordered representations. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (d x : ℕ), (∀ j ≤ d, ∃ u ∈ S, ∃ v ∈ S, u + v = j) → ¬ (∀ j ≤ d, ∃ u ∈ (S.erase x), ∃ v ∈ (S.erase x), u + v = j) →
    ∃ n ≤ d, sumRep (S : Set ℕ) n ≤ 2 ∧
      ∀ a ∈ S, ∀ b ∈ S, a + b = n → a = x ∨ b = x

/-- Open counting question. Once an early sum reaches one of the top
two multiplicities, bound the number of later uniquely represented sums
in deletion-minimal covers, uniformly in the endpoint. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ L : ℕ, ∃ M : ℕ, ∀ (d : ℕ) (S : Finset ℕ),
    S ⊆ Finset.Iic d → (∀ j ≤ d, ∃ u ∈ S, ∃ v ∈ S, u + v = j) → (∀ x ∈ S, ¬ (∀ j ≤ d, ∃ u ∈ (S.erase x), ∃ v ∈ (S.erase x), u + v = j)) →
    (∀ n, sumRep (S : Set ℕ) n ≤ 2*r+3) →
    (∃ n ≤ L, 2*r+1 < sumRep (S : Set ℕ) n) →
    ((Finset.Ioc L d).filter (fun n => sumRep (S : Set ℕ) n ≤ 2)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R1_H1_R1.H2 := by
  classical
  intro witness count r hr lower
  obtain ⟨K, hk⟩ := lower
  let D := Nat.choose (K+1) 2
  let L := 2*D+1
  obtain ⟨M, hm⟩ := count r hr L
  let B := L+1+M
  refine ⟨L+1 + Nat.choose (B+B+1) 2, ?_⟩
  intro d T _ hT cov cap
  have td := Finset.card_le_card hT
  rw [Nat.card_Iic] at td
  by_cases small : d < L
  · omega
  let F := T.powerset.filter (fun S => (∀ j ≤ d, ∃ u ∈ S, ∃ v ∈ S, u + v = j))
  have hf : T ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, cov⟩
  obtain ⟨S, hs, least⟩ := Finset.exists_min_image F Finset.card ⟨T,hf⟩
  obtain ⟨sub, cs⟩ := Finset.mem_filter.mp hs
  have st := Finset.mem_powerset.mp sub
  have minimal (x : ℕ) (hx : x ∈ S) : ¬ (∀ j ≤ d, ∃ u ∈ (S.erase x), ∃ v ∈ (S.erase x), u + v = j) := by
    intro ce
    have h := least (S.erase x) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans st), ce⟩)
    exact (Finset.card_erase_lt_of_mem hx).not_ge h
  have sc (n : ℕ) : sumRep (S : Set ℕ) n ≤ 2*r+3 :=
    (OMA.R_Erdos28_erdos_28_R1.monotone_count
      (show (S : Set ℕ) ⊆ (T : Set ℕ) from st) n).trans ((cap n).trans (by omega))
  have deg (e : ℕ) (U : Finset ℕ) (he : e ∈ U) (hu : U ⊆ Finset.Iic e)
      (cu : (∀ j ≤ e, ∃ u ∈ U, ∃ v ∈ U, u + v = j)) (c : ∀ n, sumRep (U : Set ℕ) n ≤ 2*r+1) : e ≤ D := by
    have size := OMA.Erdos28Capacity.prefix_capacity U e cu
    dsimp only at size
    rw [show U.filter (fun a => a ≤ e) = U from
      Finset.filter_true_of_mem (fun a ha => Finset.mem_Iic.mp (hu ha))] at size
    have k := hk e U he hu cu c
    have h : Nat.choose (U.card+1) 2 ≤ D := Nat.choose_le_choose 2 (by omega)
    omega
  let P := S.filter (· ≤ L)
  have cp : (∀ j ≤ L, ∃ u ∈ P, ∃ v ∈ P, u + v = j) := by
    intro n hn
    obtain ⟨a,ha,b,hb,e⟩ := cs n (by omega)
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,by omega⟩,b,Finset.mem_filter.mpr ⟨hb,by omega⟩,e⟩
  obtain ⟨n, hn, big⟩ := OMA.Erdos28Transfer.obstruction_of_degree_bound
    (2*r+1) D (by omega) deg P
    (fun _ h => Finset.mem_Iic.mpr (Finset.mem_filter.mp h).2) cp
  have mono := OMA.R_Erdos28_erdos_28_R1.monotone_count
    (show (P : Set ℕ) ⊆ (S : Set ℕ) from Finset.filter_subset _ _) n
  have late := hm d S (st.trans hT) cs minimal sc ⟨n,hn,big.trans_le mono⟩
  let W := Finset.Iic L ∪ ((Finset.Ioc L d).filter (fun i => sumRep (S : Set ℕ) i ≤ 2))
  have wb : W.card ≤ B := by
    apply (Finset.card_union_le _ _).trans
    rw [Nat.card_Iic]
    exact Nat.add_le_add_left late _
  have reps (i : ℕ) : ∃ a b : ℕ, i ≤ d → a ∈ S ∧ b ∈ S ∧ a+b=i := by
    by_cases h : i ≤ d
    · obtain ⟨a,ha,b,hb,e⟩ := cs i h
      exact ⟨a,b,fun _ => ⟨ha,hb,e⟩⟩
    · exact ⟨0,0,fun hi => (h hi).elim⟩
  choose a b hab using reps
  have incl : S ⊆ W.image a ∪ W.image b := by
    intro x hx
    obtain ⟨i,hi,low,uses⟩ := witness S d x cs (minimal x hx)
    have iw : i ∈ W := by
      apply Finset.mem_union.mpr
      by_cases h : i ≤ L
      · exact Or.inl (Finset.mem_Iic.mpr h)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hi⟩,low⟩)
    obtain ⟨ha,hb,e⟩ := hab i hi
    apply Finset.mem_union.mpr
    rcases uses _ ha _ hb e with h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨i,iw,h⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨i,iw,h⟩)
  have sb : S.card ≤ B+B := (Finset.card_le_card incl).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans wb) (Finset.card_image_le.trans wb)))
  have size := OMA.Erdos28Capacity.prefix_capacity S d cs
  dsimp only at size
  have bound : Nat.choose ((S.filter (fun a => a ≤ d)).card+1) 2 ≤
      Nat.choose (B+B+1) 2 :=
    Nat.choose_le_choose 2 (Nat.add_le_add_right ((Finset.card_filter_le _ _).trans sb) 1)
  omega

end OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1
