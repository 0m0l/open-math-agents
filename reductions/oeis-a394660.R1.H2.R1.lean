import OMAReductions.R_oeis_a394660_R1

/-! Replace the cardinal inequality by a missing prime in the
semiprime image. Ordered prime factor pairs give an injective
map to their products. Six fixed mixed shifts are removed
before grouping the remaining primes by their residue modulo seven. -/
namespace OMA.R_oeis_a394660_R1_H2_R1

open Finset

private def Mixed (p n : ℕ) : Prop := ∃ a b : ℕ, p-n=6*(2^a*3^b)

private def Quick (p : ℕ) : Prop :=
  ∃ n : ℕ, n.Prime ∧ n<p ∧ (p-n=6 ∨ p-n=12 ∨ p-n=18 ∨ p-n=24 ∨ p-n=36 ∨ p-n=48)

private def Axis (p : ℕ) : Prop :=
  ∃ q k : ℕ, q.Prime ∧ q<p ∧ (p-q=2^k ∨ p-q=3^k)

private noncomputable def Sifted (p : ℕ) : Finset ℕ := by
  classical
  exact (Ico 2 p).filter fun n => Mixed p n ∧ n<n.minFac^3

private noncomputable def Products (p : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Icc 2 p.sqrt) ×ˢ range p).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1≤z.2 ∧ z.2<z.1^2 ∧ z.1*z.2<p ∧
    Mixed p (z.1*z.2) ∧ z.1%3≠z.2%3

private theorem min_product {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (le : u≤v) :
    (u*v).minFac=u := by
  have udiv : u ∣ u*v := dvd_mul_right u v
  apply (Nat.minFac_le_of_dvd hu.two_le udiv).antisymm
  have hne : u*v≠1 := by nlinarith [hu.two_le,hv.two_le]
  have hp := Nat.minFac_prime hne
  have hd := Nat.minFac_dvd (u*v)
  rcases hp.dvd_mul.mp hd with h | h
  · rcases (Nat.dvd_prime hu).mp h with h | h
    · exact (hp.ne_one h).elim
    · exact h.symm.le
  · rcases (Nat.dvd_prime hv).mp h with h | h
    · exact (hp.ne_one h).elim
    · exact le.trans_eq h.symm

private theorem strictCount {p q : ℕ} (prime : q.Prime) (lt : q<p)
    (mix : Mixed p q) : (Products p).card < (Sifted p).card := by
  classical
  let f := fun z : ℕ × ℕ => z.1*z.2
  have facts (z : ℕ × ℕ) (hz : z∈Products p) :
      z.1.Prime ∧ z.2.Prime ∧ z.1≤z.2 ∧ z.2<z.1^2 ∧ f z<p ∧
      Mixed p (f z) := by
    have h := (mem_filter.mp (show z∈((Icc 2 p.sqrt) ×ˢ range p).filter _ from hz)).2
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  have inside : (Products p).image f ⊆ Sifted p := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨a,b,le,band,less,gap⟩ := facts z hz
    change f z ∈ (Ico 2 p).filter _
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,less⟩,gap,?_⟩
    · dsimp [f]
      nlinarith [a.two_le,b.two_le]
    · change z.1*z.2 < (z.1*z.2).minFac^3
      rw [min_product a b le,pow_succ']
      exact Nat.mul_lt_mul_of_pos_left band a.pos
  have inject : Set.InjOn f (Products p : Set (ℕ × ℕ)) := by
    intro x hx y hy eq
    obtain ⟨a,b,le,_,_,_⟩ := facts x hx
    obtain ⟨c,d,le',_,_,_⟩ := facts y hy
    have e := congrArg Nat.minFac eq
    change (x.1*x.2).minFac=(y.1*y.2).minFac at e
    rw [min_product a b le,min_product c d le'] at e
    refine Prod.ext e ?_
    change x.1*x.2=y.1*y.2 at eq
    rw [← e] at eq
    exact Nat.eq_of_mul_eq_mul_left a.pos eq
  have present : q∈Sifted p := by
    change q∈(Ico 2 p).filter _
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨prime.two_le,lt⟩,mix,?_⟩
    rw [prime.minFac_eq,pow_succ']
    nlinarith [prime.two_le]
  have absent : q∉(Products p).image f := by
    intro h
    obtain ⟨z,hz,eq⟩ := mem_image.mp h
    obtain ⟨a,b,_,_,_,_⟩ := facts z hz
    change z.1*z.2=q at eq
    exact Nat.not_prime_mul a.ne_one b.ne_one (eq.symm ▸ prime)
  rw [← card_image_of_injOn inject]
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inside,fun eq => absent (eq.symm ▸ present)⟩)

def H1 : Prop := ∀ p : ℕ, p.Prime → 3≤p → ¬Axis p → p%3=2 → ¬Quick p →
  (p%7=1 ∨ p%7=2 ∨ p%7=4) → ∃ q : ℕ, q.Prime ∧ q<p ∧ Mixed p q

def H2 : Prop := ∀ p : ℕ, p.Prime → 3≤p → ¬Axis p → p%3=2 → ¬Quick p →
  (p%7=3 ∨ p%7=5 ∨ p%7=6) → ∃ q : ℕ, q.Prime ∧ q<p ∧ Mixed p q

theorem main : H1 → H2 → OMA.R_oeis_a394660_R1.H2 := by
  intro h₁ h₂ p prime three axis one
  change (Products p).card < (Sifted p).card
  by_cases quick : Quick p
  · obtain ⟨q,hq,lt,eq | eq | eq | eq | eq | eq⟩ := quick
    · exact strictCount hq lt ⟨0,0,by simpa using eq⟩
    · exact strictCount hq lt ⟨1,0,by simpa using eq⟩
    · exact strictCount hq lt ⟨0,1,by simpa using eq⟩
    · exact strictCount hq lt ⟨2,0,by simpa using eq⟩
    · exact strictCount hq lt ⟨1,1,by simpa using eq⟩
    · exact strictCount hq lt ⟨3,0,by simpa using eq⟩
  have nonzero : p%7≠0 := by
    intro h
    rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h) with _ | he
    all_goals omega
  obtain ⟨q,hq,lt,gap⟩ : ∃ q, q.Prime ∧ q<p ∧ Mixed p q := by
    by_cases h : p%7=1 ∨ p%7=2 ∨ p%7=4
    · exact h₁ p prime three axis one quick h
    · exact h₂ p prime three axis one quick (by omega)
  exact strictCount hq lt gap

end OMA.R_oeis_a394660_R1_H2_R1
