import OMAReductions.R_Erdos241_erdos_241_R2

namespace OMA.R_Erdos241_erdos_241_R2_H2_R2

open Finset

/-- Prime gaps on the cube-root scale. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∃ p : ℕ, p.Prime ∧
    p ^ 3 ≤ N ∧ k ^ 3 * N ≤ (k + 1) ^ 3 * p ^ 3

/-- Finite Bose–Chowla construction at prime parameters. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ A : Finset ℕ, A ⊆ Icc 1 (p ^ 3) ∧ (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
    (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) ∧ A.card = p

/-- The open packing estimate for the signed sumset A + A - A. -/
def H3 : Prop :=
  ∀ d : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ A : Finset ℕ,
    A ⊆ Icc 1 N → (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
    (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) → d * (2 * (((A ×ˢ A ×ˢ A).image (fun t : ℕ × ℕ × ℕ => (t.1 : ℤ) + t.2.1 - t.2.2))).card) ≤ (d + 1) * N

lemma count_bound (A : Finset ℕ) (h : (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
    (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v)) :
    A.card ^ 3 ≤ 2 * (((A ×ˢ A ×ˢ A).image (fun t : ℕ × ℕ × ℕ => (t.1 : ℤ) + t.2.1 - t.2.2))).card + 2 * A.card ^ 2 := by
  let T := A ×ˢ A ×ˢ A
  let G := T.filter fun t => t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1
  let code := fun t : ℕ × ℕ × ℕ => ((fun t : ℕ × ℕ × ℕ => (t.1 : ℤ) + t.2.1 - t.2.2) t, decide (t.1 ≤ t.2.1))
  have inj : Set.InjOn code G := by
    rintro ⟨a,b,c⟩ ht ⟨x,y,z⟩ hu he
    simp [G,T] at ht hu
    obtain ⟨⟨ha,hb,hc⟩,hca,hcb⟩ := ht
    obtain ⟨⟨hx,hy,hz⟩,hzx,hzy⟩ := hu
    simp [code] at he
    have eq := h (a ::ₘ b ::ₘ z ::ₘ 0) (x ::ₘ y ::ₘ c ::ₘ 0)
      (by simp) (by simp) (by simp [ha,hb,hz]) (by simp [hx,hy,hc])
      (by simp; omega)
    have mc : c ∈ a ::ₘ b ::ₘ z ::ₘ (0 : Multiset ℕ) := by rw [eq]; simp
    have ma : a ∈ x ::ₘ y ::ₘ c ::ₘ (0 : Multiset ℕ) := by rw [← eq]; simp
    simp at mc ma
    exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
  have hg : G.card ≤ 2 * (((A ×ˢ A ×ˢ A).image (fun t : ℕ × ℕ × ℕ => (t.1 : ℤ) + t.2.1 - t.2.2))).card := by
    have sub : G.image code ⊆ ((A ×ˢ A ×ˢ A).image (fun t : ℕ × ℕ × ℕ => (t.1 : ℤ) + t.2.1 - t.2.2)) ×ˢ (univ : Finset Bool) := by
      intro p hp
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_image_of_mem (fun t : ℕ × ℕ × ℕ => (t.1 : ℤ) + t.2.1 - t.2.2) (mem_filter.mp ht).1, mem_univ _⟩
    simpa [card_image_of_injOn inj, mul_comm] using card_le_card sub
  let D := A ×ˢ A
  let L := D.image fun p => (p.1,p.2,p.1)
  let R := D.image fun p => (p.1,p.2,p.2)
  have sub : T ⊆ G ∪ (L ∪ R) := by
    rintro ⟨a,b,c⟩ ht
    have hab : (a,b) ∈ D := by simp [D]; simp [T] at ht; tauto
    by_cases e : c = a
    · subst c; exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hab))
    by_cases f : c = b
    · subst c; exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hab))
    exact mem_union_left _ (mem_filter.mpr ⟨ht,e,f⟩)
  have hl : L.card ≤ D.card := card_image_le
  have hr : R.card ≤ D.card := card_image_le
  have ht := (card_le_card sub).trans (card_union_le _ _)
  have hu := card_union_le L R
  simp only [T,D,card_product] at ht hl hr
  rw [pow_succ, sq, mul_assoc]
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos241_erdos_241_R2.H2 := by
  classical
  intro hp hb hs k
  obtain ⟨M,hm⟩ := hp k
  obtain ⟨L,hl⟩ := hs (k+2)
  refine ⟨max (max M L) ((2*(k+2))^3), ?_⟩
  intro N hn
  obtain ⟨p,pr,pn,pk⟩ := hm N (by omega)
  obtain ⟨A,ha,ba,ca⟩ := hb p pr
  have lower : p ≤ Erdos241.f N 3 := by
    unfold Erdos241.f
    rw [← ca]
    apply le_sup (f := Finset.card)
    exact mem_filter.mpr ⟨mem_powerset.mpr (ha.trans (Icc_subset_Icc le_rfl pn)),ba⟩
  refine ⟨pk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower 3)), ?_⟩
  have bound : ∀ B : Finset ℕ, B ⊆ Icc 1 N → (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
    (∀ x ∈ u, x ∈ B) → (∀ x ∈ v, x ∈ B) → u.sum = v.sum → u = v) →
      (k+1)^3 * B.card^3 ≤ (k+2)^3 * N := by
    intro B sub good
    by_cases small : B.card ≤ 2*(k+2)
    · exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3)
        ((Nat.pow_le_pow_left small 3).trans (by omega))
    have pack := hl N (by omega) B sub good
    have cnt := Nat.mul_le_mul_left (k+2) (count_bound B good)
    have err := Nat.mul_le_mul_right (B.card^2) (show 2*(k+2) ≤ B.card by omega)
    have core : (k+1)*B.card^3 ≤ (k+3)*N := by
      linarith only [pack,cnt,err]
    calc
      _ = (k+1)^2 * ((k+1)*B.card^3) := by ring
      _ ≤ (k+1)^2 * ((k+3)*N) := Nat.mul_le_mul_left _ core
      _ ≤ _ := by
        rw [← mul_assoc]
        apply Nat.mul_le_mul_right
        nlinarith
  unfold Erdos241.f
  generalize hC : ((Icc 1 N).powerset.filter (fun B => (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
    (∀ x ∈ u, x ∈ B) → (∀ x ∈ v, x ∈ B) → u.sum = v.sum → u = v))) = C
  by_cases ne : C.Nonempty
  · obtain ⟨B,b,e⟩ := exists_mem_eq_sup C ne Finset.card
    rw [e]
    rw [← hC] at b
    exact bound B (mem_powerset.mp (mem_filter.mp b).1) (mem_filter.mp b).2
  · simp [not_nonempty_iff_eq_empty.mp ne]

end OMA.R_Erdos241_erdos_241_R2_H2_R2
