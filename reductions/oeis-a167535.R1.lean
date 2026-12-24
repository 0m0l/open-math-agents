import OMAStatements.S_oeis_a167535
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A167535 (fixed-suffix question of Robert Israel).
-- A rough-value sieve and a one-sided Liouville sign condition.
namespace OMA.R_oeis_a167535_R1
open Finset
open scoped Classical
noncomputable section

/-- For these quadratics, pass from solvability of every fixed sieve
to unbounded counts along a sequence of growing cubic cutoffs. -/
def H1 : Prop :=
  ∀ b : ℕ, b.Coprime 10 →
    let F (a : ℕ) := a^2 * 10^(Nat.digits 10 (b^2)).length + b^2
    (∀ T : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ t p : ℕ, p.Prime → p ≤ T → ¬ p ∣ F (D*(1+t*b))) →
    ∀ A C : ℕ, ∃ N : ℕ, A < N ∧ C <
      ((Ioc N (2*N)).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ F a → F (2*N) < p^3)).card

/-- A parity estimate. An upper bound suffices, even one depending on b. -/
def H2 : Prop :=
  ∀ b : ℕ, b.Coprime 10 →
    let F (a : ℕ) := a^2 * 10^(Nat.digits 10 (b^2)).length + b^2
    ∃ C : ℕ, ∀ N : ℕ, (∑ a ∈ Ioc N (2*N) with
      (∀ p : ℕ, p.Prime → p ∣ F a → F (2*N) < p^3),
        (-1:ℤ) ^ (F a).primeFactorsList.length) ≤ C

/-- All fixed finite sieves have an explicit escaping progression.
Proved here without any distributional assumptions. -/
def H3 : Prop :=
  ∀ b : ℕ, b.Coprime 10 →
    let F (a : ℕ) := a^2 * 10^(Nat.digits 10 (b^2)).length + b^2
    ∀ T : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ t p : ℕ, p.Prime → p ≤ T → ¬ p ∣ F (D*(1+t*b))

theorem H3_holds : H3 := by
  intro b hb F T
  let S := (Icc 2 T).filter (fun q => Nat.Prime q ∧ ¬ q ∣ b)
  let D := ∏ q ∈ S, q
  have pos : 0 < D := prod_pos (fun _ h => (mem_filter.mp h).2.1.pos)
  refine ⟨D,pos,?_⟩
  intro t p hp pt cut
  unfold F at cut
  by_cases pb : p ∣ b
  · have not10 : ¬ p ∣ 10 := by
      intro h
      have g := Nat.dvd_gcd pb h
      rw [hb.gcd_eq_one] at g
      exact hp.ne_one (Nat.dvd_one.mp g)
    have diff : ¬ p ∣ D := by
      intro h
      obtain ⟨q,hq,pq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp h
      obtain ⟨prime,nb⟩ := (mem_filter.mp hq).2
      exact nb ((Nat.dvd_prime prime).mp pq |>.resolve_left hp.ne_one ▸ pb)
    have dv := (Nat.dvd_add_iff_left (dvd_pow pb (by decide : 2≠0))).mpr cut
    have u := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp dv).resolve_right
      (fun h => not10 (hp.dvd_of_dvd_pow h)))
    have v := (hp.dvd_mul.mp u).resolve_left diff
    exact hp.ne_one (Nat.dvd_one.mp
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right pb t)).mpr v))
  · have mem : p ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,pt⟩,hp,pb⟩
    have q : p ∣ D := dvd_prod_of_mem (fun q : ℕ => q) mem
    have w := dvd_pow (dvd_mul_of_dvd_left q (1+t*b)) (by decide : 2≠0)
    exact pb (hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left w _)).mpr cut))

lemma two_factors {m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime)
    (rough : ∀ p : ℕ, p.Prime → p ∣ m → m < p^3) :
    m.primeFactorsList.length = 2 := by
  have prod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  have all (p) (h : p ∈ m.primeFactorsList) : 0 < p ∧ m < p^3 :=
    ⟨(Nat.prime_of_mem_primeFactorsList h).pos,
      rough p (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h)⟩
  cases e : m.primeFactorsList with
  | nil => rw [e,List.prod_nil] at prod; omega
  | cons a xs =>
    cases xs with
    | nil =>
      have ap : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [e]; simp)
      simp [e] at prod
      exact (hc (prod ▸ ap)).elim
    | cons b ys =>
      cases ys with
      | nil => rfl
      | cons c tail =>
        rw [e] at all prod
        have rest : 0 < tail.prod := List.prod_pos fun x h => (all x (by simp [h])).1
        let p := min a (min b c)
        have sub : p ∈ a::b::c::tail := by
          unfold p
          rcases min_choice a (min b c) with d|d
          · simp [d]
          · rcases min_choice b c with z|z <;> rw [d,z] <;> simp
        have g := (all p sub).2
        have pa : p ≤ a := min_le_left _ _
        have pb : p ≤ b := (min_le_right a (min b c)).trans (min_le_left _ _)
        have pc : p ≤ c := (min_le_right a (min b c)).trans (min_le_right _ _)
        have lower : p^3 ≤ m := by
          rw [← prod]
          simp only [List.prod_cons]
          calc
            _ = p*(p*(p*1)) := by ring
            _ ≤ _ := by gcongr; exact rest
        exact (g.not_ge lower).elim

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a167535.main := by
  intro grow parity fixed b hb
  let F (a : ℕ) := a^2 * 10^(Nat.digits 10 (b^2)).length + b^2
  obtain ⟨C,hC⟩ := parity b hb
  apply Set.infinite_of_forall_exists_gt
  intro A
  obtain ⟨N,an,large⟩ := grow b hb (fixed b hb) (A+1) C
  let S := (Ioc N (2*N)).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ F a → F (2*N) < p^3)
  change C < S.card at large
  have gt (a : ℕ) (h : a ∈ S) : a ≤ F a := by
    calc
      a ≤ a^2 := by nlinarith [Nat.zero_le a]
      _ ≤ a^2 * 10^(Nat.digits 10 (b^2)).length := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ _ := Nat.le_add_right _ _
  have good : ∃ a ∈ S, (F a).Prime := by
    by_contra! bad
    have e : (∑ a ∈ S, (-1:ℤ)^(F a).primeFactorsList.length) = S.card := by
      calc
        _ = ∑ _a ∈ S, (1:ℤ) := by
          refine sum_congr rfl fun a h => ?_
          obtain ⟨u,v⟩ := mem_Ioc.mp (mem_filter.mp h).1
          have m : 1 < F a := by have := gt a h;omega
          have top : F a ≤ F (2*N) := by unfold F;gcongr
          rw [two_factors m (bad a h) (fun p hp d =>
            top.trans_lt ((mem_filter.mp h).2 p hp d))]
          norm_num
        _ = _ := by simp
    have le : (S.card:ℤ) ≤ C := by rw [← e]; exact hC N
    exact (not_le.mpr large) (by exact_mod_cast le)
  obtain ⟨a,h,prime⟩ := good
  have v := (mem_Ioc.mp (mem_filter.mp h).1).1
  exact ⟨F a,⟨prime,a,by omega,rfl⟩,(show A < a by omega).trans_le (gt a h)⟩

end
end OMA.R_oeis_a167535_R1
