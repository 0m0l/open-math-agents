import OMAReductions.R_oeis_a275972_R2

-- Reduction oeis-a275972.R2.H3.R1 of step oeis-a275972.R2.H3
-- Credit: @a458312
-- Source: https://oeis.org/A275972
/-!
Change the parameter from total to excess e over the pigeonhole minimum
2^j-1. For a fixed excess there are now only finitely many sizes to check.
Eventual stability with a cubic threshold in the excess was observed by
@wzwzwz9394 (Left to Solve notes, 2026-12-12). The first hypothesis asks
for a specific quadratic threshold. The second isolates two exact boundary
cases by a dominant-maximum argument. The remaining comparison has both
an upper and a lower bound on 2^j in terms of the excess.

The reduction uses the core bijection of R2, including the observation of
@sunidhiashtekar that one can remove a common dominant contribution.
-/
namespace OMA.R_oeis_a275972_R2_H3_R1
open Finset

/-- A common cutoff for stability, with the size increasing and the excess fixed. -/
def H1 : Prop :=
  let D := fun (j n : ℕ) => (((Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => s.card = j)).card
  ∀ k e : ℕ, 8*(e+1)^2 ≤ 2^k →
    D (k+1) (2^(k+1)-1+e) = D k (2^k-1+e)

/-- Dominance at excess five and seven in the stated ranges of sizes. -/
def H2 : Prop :=
  ∀ (k n : ℕ) (s : Finset ℕ), ((3 ≤ k ∧ n = 2^(k+1)+4) ∨ (5 ≤ k ∧ n = 2^(k+1)+6)) →
    s.card = k+1 → s.sum id = n → (∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B) →
    ∃ z ∈ s, n < 2*z

/-- Only sizes below the quadratic cutoff in the excess remain.
Here j counts the parts before deleting the maximum. -/
def H3 : Prop :=
  let D := fun (j n : ℕ) => (((Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => s.card = j)).card
  ∀ j n : ℕ, 3 ≤ j → Even n → 2^j+4 ≤ n → n < 512*j*3^j →
    (4 ≤ j → 2^j+6 ≤ n) → (6 ≤ j → 2^j+8 ≤ n) →
    2^j < 16*(n+2-2^j)^2 → D j n ≤ D j (n-1)

lemma dominant_empty (h2 : H2) (k n : ℕ) (hn : ((3 ≤ k ∧ n = 2^(k+1)+4) ∨ (5 ≤ k ∧ n = 2^(k+1)+6))) :
    let G := fun s : Finset ℕ => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B
    let C := fun w : ℕ => ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w) ∧ n ≤ 2*c.sum id)
    C n = ∅ := by
  intro G C
  apply eq_empty_of_forall_notMem
  intro c hc
  obtain ⟨_,hk,hg,hs,hm,hf,ht⟩ := mem_filter.mp hc
  let y := n - c.sum id
  have hy : y + c.sum id = n := Nat.sub_add_cancel hs.le
  have hmax (z) (hz : z ∈ c) : z < y := by have := hm z hz; omega
  have hne : y ∉ c := fun h => (lt_irrefl _ (hmax y h))
  have hcard : (insert y c).card = k+1 := by rw [card_insert_of_notMem hne,hk]
  have hsum : (insert y c).sum id = n := by rw [sum_insert hne,id_eq]; exact hy
  have hgood : G (insert y c) :=
    (OMA.R_oeis_a275972_R2.extension G (fun _ => Iff.rfl) c hne).mpr ⟨hg,by rwa [hy]⟩
  obtain ⟨z,hz,hz'⟩ := h2 k n _ hn hcard hsum hgood
  rcases mem_insert.mp hz with rfl|hl
  · omega
  have := hmax z hl
  omega

lemma dominant_le (h2 : H2) (k n : ℕ) (he : Even n) (hn : ((3 ≤ k ∧ n = 2^(k+1)+4) ∨ (5 ≤ k ∧ n = 2^(k+1)+6))) :
    let D := fun (j n : ℕ) => (((Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => s.card = j)).card
    D (k+1) n ≤ D (k+1) (n-1) := by
  intro D
  let G := fun s : Finset ℕ => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B
  let C := fun w : ℕ => ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w) ∧ n ≤ 2*c.sum id)
  let b := ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧ 2*c.sum id < n).card
  have eq (w : ℕ) (hw : n ≤ w+1) (hw' : w ≤ n+1) :
      D (k+1) w = b + (C w).card :=
    OMA.R_oeis_a275972_R2.separation G (fun _ => Iff.rfl) k n w he hw hw'
  have ht : C n = ∅ := dominant_empty h2 k n hn
  rw [eq n (by omega) (by omega),eq (n-1) (by omega) (by omega),ht,card_empty,add_zero]
  exact Nat.le_add_right _ _

lemma drop_size (h1 : H1) (k n : ℕ) (hk : 3 ≤ k+1)
    (he : Even n) (hn : 2^(k+1)+4 ≤ n) (hb : 16*(n+2-2^(k+1))^2 ≤ 2^(k+1)) :
    let D := fun (j n : ℕ) => (((Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => s.card = j)).card
    3 ≤ k ∧ Even (n-2^k) ∧ 2^k+4 ≤ n-2^k ∧ n-2^k < 512*k*3^k ∧
    D (k+1) n = D k (n-2^k) ∧ D (k+1) (n-1) = D k (n-2^k-1) := by
  intro D
  let e := n+1-2^(k+1)
  have he5 : 5 ≤ e := by omega
  have hb' : 8*(e+1)^2 ≤ 2^k := by
    rw [show n+2-2^(k+1) = e+1 by omega,pow_succ' 2 k] at hb
    omega
  have hlarge : e+8 ≤ 2^k := by nlinarith
  have hk3 : 3 ≤ k := by
    by_contra ht
    have hh : 2^k ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 2)
    omega
  have hpow : 2^(k+1) = 2*2^k := pow_succ' _ _
  have h₁ : D (k+1) (2^(k+1)-1+e) = D k (2^k-1+e) := h1 _ _ hb'
  have h₂ : D (k+1) (2^(k+1)-1+(e-1)) = D k (2^k-1+(e-1)) :=
    h1 _ _ (le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)) hb')
  refine ⟨hk3,?_,by omega,?_,?_,?_⟩
  · obtain ⟨m,hm⟩ := he
    have ht : 2^k = 2*2^(k-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    exact ⟨m-2^(k-1),by omega⟩
  · have hh : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
    have := Nat.mul_le_mul_right (3^k) (show 2 ≤ 512*k by omega)
    omega
  · rwa [show 2^(k+1)-1+e = n by omega,show 2^k-1+e = n-2^k by omega] at h₁
  rwa [show 2^(k+1)-1+(e-1) = n-1 by omega,
    show 2^k-1+(e-1) = n-2^k-1 by omega] at h₂

lemma even_compare (h1 : H1) (h2 : H2) (h3 : H3) :
    let D := fun (j n : ℕ) => (((Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => s.card = j)).card
    ∀ j n : ℕ, 3 ≤ j → Even n → 2^j+4 ≤ n → n < 512*j*3^j → D j n ≤ D j (n-1) := by
  intro D j
  induction j with
  | zero => intro n hj; omega
  | succ k ih =>
    intro n hk he hn hu
    by_cases hnear : ((3 ≤ k ∧ n = 2^(k+1)+4) ∨ (5 ≤ k ∧ n = 2^(k+1)+6))
    · exact dominant_le h2 k n he hnear
    by_cases hsmall : 2^(k+1) < 16*(n+2-2^(k+1))^2
    · have hp : 2^(k+1) = 2*2^k := pow_succ' _ _
      obtain ⟨m,hm⟩ := he
      exact h3 (k+1) n hk ⟨m,hm⟩ hn hu (by omega) (by omega) hsmall
    obtain ⟨hk',he',hn',hu',hl,hr⟩ := drop_size h1 k n hk he hn (le_of_not_gt hsmall)
    exact le_trans hl.le ((ih _ hk' he' hn' hu').trans hr.ge)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a275972_R2.H3 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a275972_R2.H3
  intro G k n hk he hn hu C
  let D := fun (j n : ℕ) => (((Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => s.card = j)).card
  let b := ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧ 2*c.sum id < n).card
  have eq (w : ℕ) (hw : n ≤ w+1) (hw' : w ≤ n+1) :
      D (k+1) w = b + (C w).card :=
    OMA.R_oeis_a275972_R2.separation G (fun _ => Iff.rfl) k n w he hw hw'
  have step : D (k+1) n ≤ D (k+1) (n-1) :=
    even_compare h1 h2 h3 (k+1) n (by omega) he hn hu
  rw [eq n (by omega) (by omega),eq (n-1) (by omega) (by omega)] at step
  exact le_trans (card_filter_le _ _) (Nat.le_of_add_le_add_left step)

end OMA.R_oeis_a275972_R2_H3_R1
