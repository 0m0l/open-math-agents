import OMAStatements.S_mo_38411

open OMA.S_mo_38411 Finset

theorem OMA.solution : type_of% @OMA.S_mo_38411.main := by
  intro k n hn
  classical
  have h0 := hn.ne'
  have h1 {p} (hp : p.Prime) {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (h : p ∣ s.prod id) : p ∈ s :=
    let ⟨q, hq, d⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    (Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp d ▸ hq
  have hp {u} (hu : u ∈ n.primeFactors.powersetCard k) q (hq : q ∈ u) :=
    Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hu).1 hq)
  rw [← card_powersetCard, ← card_image_of_injOn (f := fun s : Finset ℕ => s.prod id) fun s hs t ht he => by
    ext p; dsimp at he
    exact ⟨fun h => h1 (hp hs p h) (hp ht) (he ▸ dvd_prod_of_mem id h),
      fun h => h1 (hp ht p h) (hp hs) (he.symm ▸ dvd_prod_of_mem id h)⟩]
  simp only [lam, ← card_filter]; congr 1; ext d
  simp only [mem_filter, Nat.mem_divisors, mem_image, mem_powersetCard]
  exact ⟨by rintro ⟨⟨hd, _⟩, s, hk, hq, rfl⟩; exact ⟨s, ⟨fun p h => Nat.mem_primeFactors.mpr ⟨hq p h, (dvd_prod_of_mem id h).trans hd, h0⟩, hk⟩, rfl⟩,
    by rintro ⟨s, hs, rfl⟩; exact ⟨⟨(prod_dvd_prod_of_subset _ _ _ hs.1).trans (Nat.prod_primeFactors_dvd n), h0⟩, s, hs.2, hp (mem_powersetCard.mpr hs), rfl⟩⟩
