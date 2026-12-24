import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R1.H3.R1 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R1.H3
-- Credit: @SeokhunEom

/-!
Use the offsets of seven consecutive square bases from the first one.
H1 bounds the possible initial pairs of gaps at fixed offsets, without
any constraint on the rank or the sizes of the offsets. H2 asks for a
packing bound when distinct paths never share a window of offsets, even at
different positions. Separation uses only the square bases.

A maximal packing of size m yields at most k*m windows meeting all paths.
The threshold may depend on k, so we can absorb this factor before applying
the short-window bound. The saving is independent of the dimension.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H3_R1

open Finset
open scoped Classical

/-- One set of offsets for six steps. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ N ≥ T, ∀ H : ℕ → ℤ, ∃ S : Finset (ℤ × ℤ), S.card^96 ≤ N^95 ∧
      ∀ a q : ℕ → ℕ,
      (∀ i ≤ 6, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < 6, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      (∀ t ≤ 6, (q t:ℤ) = (q 0:ℤ) + H t) →
        ((q 1:ℤ)-q 0, (a 1:ℤ)-a 0) ∈ S

/-- Pack paths in one linear space with pairwise disjoint sets of windows.
Only the q coordinates are used in the disjointness requirement. -/
def H2 : Prop :=
  ∀ R : ℕ, 0 < R →
    ∃ k T : ℕ, 6 ≤ k ∧ ∀ N ≥ T, ∀ V : Submodule ℚ (Fin k × Bool → ℚ),
      Module.finrank ℚ V < R →
      (∃ p : ℕ, 1 < p ∧ p^(2*(191+1)) ≤ N ∧
        ∀ e : Fin R → Fin k × Bool, ∃ c b : Fin R → Fin p, c ≠ b ∧
          ∀ v ∈ V, ∑ i, (((c i:ℕ):ℚ)-((b i:ℕ):ℚ))*v (e i) = 0) →
      ∀ A : Finset (ℕ → ℕ),
      (∀ q ∈ A, ∃ a : ℕ → ℕ,
      (∀ i ≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) ∧
      (∀ i < k+1, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) ∧
      (fun j : Fin k × Bool => ((if j.2 then (a (j.1.val+1):ℤ)-a j.1
          else (q (j.1.val+1):ℤ)-q j.1 : ℤ):ℚ)) ∈ V) →
      (∀ q ∈ A, ∀ r ∈ A, q ≠ r →
        ∀ i j : ℕ, i+6 ≤ k → j+6 ≤ k →
          ∃ t ≤ 6, (q (i+t):ℤ)-q i ≠ (r (j+t):ℤ)-r j) →
        A.card^(192*2) ≤ N

lemma packing {α β : Type} (P : α → Prop) (I : Finset ℕ) (f : α → ℕ → β)
    {N u : ℕ} (hu : u ≠ 0) (hne : I.Nonempty)
    (bound : ∀ A : Finset α, (∀ x ∈ A, P x) →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ i ∈ I, ∀ j ∈ I, f x i ≠ f y j) →
      A.card^u ≤ N) :
    ∃ A : Finset α, A.card^u ≤ N ∧
      ∀ x, P x → ∃ i ∈ I, ∃ y ∈ A, ∃ j ∈ I, f x i = f y j := by
  let sizes : Set ℕ := {m | ∃ A : Finset α, (∀ x ∈ A, P x) ∧
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ i ∈ I, ∀ j ∈ I, f x i ≠ f y j) ∧ A.card = m}
  have ne : sizes.Nonempty := ⟨0,∅,by simp⟩
  have cap : BddAbove sizes := by
    refine ⟨N,?_⟩
    rintro _ ⟨A,p,q,rfl⟩
    exact (Nat.le_self_pow hu A.card).trans (bound A p q)
  obtain ⟨A,p,q,h⟩ := Nat.sSup_mem ne cap
  refine ⟨A,bound A p q,?_⟩
  intro x px
  by_contra! e
  have out : x ∉ A := by
    obtain ⟨i,hi⟩ := hne
    exact fun hx => e i hi x hx i hi rfl
  have big : (insert x A).card ∈ sizes := by
    refine ⟨insert x A,?_,?_,rfl⟩
    · simpa only [forall_mem_insert] using And.intro px p
    intro y hy₀ z hz₀ yz i hi j hj
    rcases mem_insert.mp hy₀ with rfl | hy <;> rcases mem_insert.mp hz₀ with rfl | hz
    · exact absurd rfl yz
    · exact e i hi z hz j hj
    · exact (e j hj y hy i hi).symm
    · exact q y hy z hz yz i hi j hj
  have u := le_csSup cap big
  rw [card_insert_of_notMem out,h] at u
  exact (Nat.not_succ_le_self _ u)

lemma product {m k N u : ℕ} (a : m^(u*2) ≤ N) (b : k^(u*2) ≤ N) :
    (m*k)^u ≤ N := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, mul_pow, sq N]
  exact Nat.mul_le_mul a b

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1.H3 := by
  rintro ⟨T,short⟩ pack
  refine ⟨191,by decide,?_⟩
  intro R hR
  obtain ⟨k,U,hk,long⟩ := pack R hR
  refine ⟨k,max (max T U) (k^(192*2)),by omega,?_⟩
  intro N hN V hd hc
  obtain ⟨tu,kn⟩ := max_le_iff.mp hN
  obtain ⟨tn,un⟩ := max_le_iff.mp tu
  let P (q : ℕ → ℕ) := ∃ a : ℕ → ℕ,
      (∀ i ≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) ∧
      (∀ i < k+1, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) ∧
      (fun j : Fin k × Bool => ((if j.2 then (a (j.1.val+1):ℤ)-a j.1
          else (q (j.1.val+1):ℤ)-q j.1 : ℤ):ℚ)) ∈ V
  let I := range (k-5)
  have idx (i : ℕ) : i ∈ I ↔ i+6 ≤ k := by
    rw [show I = range (k-5) from rfl,mem_range]
    omega
  let f (q : ℕ → ℕ) (i t : ℕ) : ℤ := if t ≤ 6 then (q (i+t):ℤ)-q i else 0
  have bound : ∀ A : Finset (ℕ → ℕ), (∀ q ∈ A, P q) →
      (∀ q ∈ A, ∀ r ∈ A, q ≠ r → ∀ i ∈ I, ∀ j ∈ I, f q i ≠ f r j) →
      A.card^(192*2) ≤ N := by
    intro A prop sep
    apply long N un V hd hc A prop
    intro q hq r hr qr i j hi hj
    by_contra! h
    apply sep q hq r hr qr i ((idx i).mpr hi) j ((idx j).mpr hj)
    funext t
    dsimp [f]
    split
    · exact h t ‹_›
    · rfl
  obtain ⟨A,b,cover⟩ := packing P I f (by decide : (192:ℕ)*2 ≠ 0)
    ⟨0,(idx 0).mpr (by omega)⟩ bound
  choose S size hit using short N tn
  let W (z : (ℕ → ℕ) × ℕ) := S (f z.1 z.2)
  have c : (A ×ˢ I).card^192 ≤ N := by
    rw [card_product]
    have il : I.card ≤ k := by simp [I]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left A.card il) _).trans
      (product (u := 192) b kn)
  refine ⟨(A ×ˢ I).biUnion W,
    OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1.unite
      (d := 95) _ W c (fun z _ => size _),?_⟩
  intro a q p g v
  obtain ⟨i,hi,r,hr,j,hj,e⟩ := cover q ⟨a,p,g,v⟩
  have h := (idx i).mp hi
  refine ⟨i,by omega,mem_biUnion.mpr ⟨(r,j),mem_product.mpr ⟨hr,hj⟩,?_⟩⟩
  change ((q (i+1):ℤ)-q i, (a (i+1):ℤ)-a i) ∈ S (f r j)
  rw [← e]
  apply hit (f q i) (fun t => a (i+t)) (fun t => q (i+t))
  · exact fun t ht => p (i+t) (by omega)
  · intro t ht
    simpa only [Nat.add_assoc] using g (i+t) (by omega)
  · intro t ht
    simp only [f,ht,↓reduceIte,add_zero]
    omega

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H3_R1
