import OMAReductions.R_Erdos41_erdos_41_R1_H2_R1

/-!
For a pair y < z, look for anchors x < y near the gap z - y.
Different scales can reuse the same anchors. Separating only the z coordinates
makes their contributions to a common interval additive.
-/

namespace OMA.R_Erdos41_erdos_41_R1_H2_R1_H1_R1

/-- Under a uniform short-pair cap, seek K ordered bands, each contributing
m different anchored gaps to a common window of length less than K*m. -/
def H1 : Prop :=
  ∀ q C b u₀ : ℕ, 4 ≤ q → 0 < C → ∃ h : ℕ, ∀ S : Finset ℕ,
    (∀ x ∈ S, x ≤ (q^(b+h+1))^3) →
    Erdos41.NtupleCondition (S : Set ℕ) 3 →
    (∀ j : ℕ, b ≤ j → j ≤ b+h → q^j ≤
      (S.filter (fun x => 8*(q^j)^3 < x ∧ x ≤ (q^(j+1))^3)).card) →
    (∀ u : ℕ, u₀ ≤ u → u ≤ q^(b+h+1) →
      ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1+u^3)).card ≤ C*u^2) →
    ∃ K m L : ℕ, q ≤ K ∧ L < K*m ∧ ∃ a : ℤ, ∃ x y z : Fin K → Fin m → ℕ,
      (∀ i j, x i j ∈ S ∧ y i j ∈ S ∧ z i j ∈ S ∧ x i j < y i j ∧ y i j < z i j) ∧
      (∀ i, Function.Injective (fun j => (x i j, y i j, z i j))) ∧
      (∀ i i', i < i' → ∀ j j', z i j < z i' j') ∧
      (∀ i j, (x i j : ℤ) + y i j - z i j ∈ Finset.Ico a (a + L))

/-- Ordered signed triples are uniquely determined by their signed sum. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, Erdos41.NtupleCondition (S : Set ℕ) 3 →
    ∀ x y z u v w : ℕ, x ∈ S → y ∈ S → z ∈ S → u ∈ S → v ∈ S → w ∈ S →
    x < y → y < z → u < v → v < w →
    (x : ℤ) + y - z = (u : ℤ) + v - w → x = u ∧ y = v ∧ z = w

theorem uniqueness : H2 := by
  intro S hS x y z u v w hx hy hz hu hv hw hxy hyz huv hvw he
  have eq : (x ::ₘ y ::ₘ {w} : Multiset ℕ) = u ::ₘ v ::ₘ {z} := by
    apply hS
    · intro t ht
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · simp
    · simp
    · simp only [Multiset.sum_cons, Multiset.sum_singleton]
      omega
  have hz' : z ∈ (x ::ₘ y ::ₘ {w} : Multiset ℕ) := by rw [eq]; simp
  have hx' : x ∈ (u ::ₘ v ::ₘ {z} : Multiset ℕ) := by rw [← eq]; simp
  have hu' : u ∈ (x ::ₘ y ::ₘ {w} : Multiset ℕ) := by rw [eq]; simp
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hz' hx' hu'
  omega

theorem main : H1 → H2 → OMA.R_Erdos41_erdos_41_R1_H2_R1.H1 := by
  intro crowd unique q C b u₀ hq hc
  obtain ⟨h, bound⟩ := crowd q C b u₀ hq hc
  refine ⟨h, fun S hs hb ho => ?_⟩
  by_contra! cap
  obtain ⟨K,m,L,_,hl,a,x,y,z,mem,inj,sep,win⟩ := bound S hs hb ho cap
  let F (p : Fin K × Fin m) : ℤ := (x p.1 p.2 : ℤ) + y p.1 p.2 - z p.1 p.2
  have hi : Function.Injective F := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    obtain ⟨hx,hy,hz,hxy,hyz⟩ := mem i j
    obtain ⟨hu,hv,hw,huv,hvw⟩ := mem k l
    obtain ⟨ex,ey,ez⟩ := unique S hb _ _ _ _ _ _ hx hy hz hu hv hw hxy hyz huv hvw he
    have e : i = k := le_antisymm
      (le_of_not_gt fun lt => (sep k i lt l j).ne ez.symm)
      (le_of_not_gt fun lt => (sep i k lt j l).ne ez)
    subst k
    exact Prod.ext rfl (inj i (Prod.ext ex (Prod.ext ey ez)))
  have sub : Finset.univ.image F ⊆ Finset.Ico a (a + L) := by
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    exact win p.1 p.2
  have hcard := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Int.card_Ico] at hcard
  omega

end OMA.R_Erdos41_erdos_41_R1_H2_R1_H1_R1
