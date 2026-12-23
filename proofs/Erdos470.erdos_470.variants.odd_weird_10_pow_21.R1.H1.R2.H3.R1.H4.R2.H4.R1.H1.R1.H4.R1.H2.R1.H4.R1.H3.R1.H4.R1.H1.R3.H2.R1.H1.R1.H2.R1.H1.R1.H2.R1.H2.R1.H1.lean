import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/- For the glue step from cutoff 31 to 39 after 3^2 * 5^e, every prime pair
   except (37, 47) followed by 53 is discharged directly by the antecedents.
   The residual (37, 47, 53) branch is closed using a divisor-sum band of
   half-width 37 extended by a divisor chain on B = 3^2 * 5^2 * 37 * 47 * 53. -/

open Finset

private def wt (s : Finset ℕ) := ∑ x ∈ s, x
private def hits (s : Finset ℕ) (i : ℕ) := ∃ t ⊆ s, wt t = i
private def band (s : Finset ℕ) (a : ℕ) :=
  ∀ i, a ≤ i → i + a ≤ wt s → hits s i

private lemma add_hit {s : Finset ℕ} {d i : ℕ} (hd : d ∉ s) (h : hits s i) :
    hits (insert d s) (d + i) := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩

private lemma old_hit {s : Finset ℕ} {d i : ℕ} (h : hits s i) :
    hits (insert d s) i := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht.trans (subset_insert _ _), rfl⟩

private lemma add_band {s : Finset ℕ} {d a : ℕ} (hd : d ∉ s) (h : band s a)
    (hb : d + 2 * a ≤ wt s + 1) : band (insert d s) a := by
  intro i hi hu
  rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
  by_cases lo : i + a ≤ wt s
  · exact old_hit (h _ hi lo)
  · rw [show i = d + (i - d) by omega]
    exact add_hit hd (h _ (by omega) (by omega))

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a * b) = sig a * sig b := h.sum_divisors_mul

private lemma sig_def {n d z : ℕ} (hn : 0 < n) (hz : 1 < z)
    (hd : d * z ∣ n) (h : ∀ k ∈ n.properDivisors, k.Deficient) : sig d < 2 * d := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right d z) hd) hn
  have hlt : d < n := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hz hp)
    (Nat.le_of_dvd hn hd)
  have hh := h d (Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right d z) hd, hlt⟩)
  unfold Nat.Deficient at hh
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private def testChain (B K L S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, u, [] => decide (S ≤ u)
  | p, u, d :: ds => decide (p < d ∧ d ∣ B ∧ (d ≤ K ∨ d + 2 * L ≤ u)) && testChain B K L S d (u + d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B * M → x + 2 * L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (init : K * v + 2 * L ≤ wt z)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds) : S * v ≤ wt z := by
  suffices ∀ ds p u, testChain B K L S p u ds →
      ∀ t ⊆ z, wt t = u * v → (∀ a ∈ t, a ≤ p * v) → S * v ≤ wt z by
    exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro p u h t sub e _
    have le : S ≤ u := by simpa [testChain] using h
    exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
  | cons d ds ih =>
    intro p u h t sub e small
    simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt, div, grow⟩, rest⟩ := h
    have w : wt t ≤ wt z := sum_le_sum_of_subset sub
    have bound : d * v + 2 * L ≤ wt z := by
      rcases grow with a | a
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2 * L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
    have mem := includeCoin _ (Nat.mul_dvd_mul div dvd) bound
    have no : d * v ∉ t := fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
    refine ih _ _ rest (insert (d * v) t) (insert_subset mem sub) ?_ ?_
    · rw [show wt (insert (d * v) t) = d * v + wt t from sum_insert no, e, add_mul, add_comm]
    · intro a ha
      rcases mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)

private def bounded (W v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → p ≤ W

private lemma bound_prod {W x y : ℕ} (hx : bounded W x) (hy : bounded W y) :
    bounded W (x * y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)

private lemma bound_pwr {W x : ℕ} (hx : x.Prime) (hl : x ≤ W) (e : ℕ) :
    bounded W (x ^ e) := by
  intro p hp hd
  rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
  exact hl

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B * M → x + 2 * L ≤ wt z → x ∈ z)
    (init : K + 2 * L ≤ wt z) (step : K * W + 2 * L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S * M ≤ wt z := by
  suffices ∀ v, v ∣ M → S * v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using init
    obtain ⟨p, pr, dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u, rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p * u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2 * L)).trans step)
    rw [add_mul, mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2 * L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

private lemma extendLarge {B K L S M W U P : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B * M → x + 2 * L ≤ wt z → x ∈ z)
    (init : K + 2 * L ≤ wt z) (step : K * W + 2 * L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (eq : M = U * P) (mx : bounded W U) (last : bounded W P ∨ K * P + 2 * L ≤ S * U)
    (hp : 0 < M) : S * M ≤ wt z := by
  subst M
  rcases last with cap | cap
  · exact extendChain includeCoin init step ds cert (bound_prod mx cap) hp
  have up := Nat.pos_of_mul_pos_right hp
  have pp := Nat.pos_of_mul_pos_left hp
  have beginBand : S * U ≤ wt z := extendChain
    (fun x hx => includeCoin x (dvd_trans hx (by rw [← mul_assoc]; exact dvd_mul_right _ _)))
    init step ds cert mx up
  suffices ∀ v, v ∣ U → S * (v * P) ≤ wt z from this U (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv up
    refine chain includeCoin (Nat.mul_dvd_mul hv (dvd_refl _)) (Nat.mul_pos vp pp) ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using cap.trans beginBand
    obtain ⟨p, pr, dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u, rfl⟩ := dv
    have pu := Nat.pos_of_mul_pos_left vp
    have ul : u < p * u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt pu
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right (u * P) ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2 * L)).trans step)
    rw [add_mul, mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2 * L) (show 1 ≤ u * P from Nat.mul_pos pu pp)
    rw [mul_one] at extra
    rw [mul_assoc p]
    omega

private lemma powFive (a : ℕ) : 4 * sig (5 ^ a) ≤ 5 * 5 ^ a := by
  rw [show sig (5 ^ a) = ∑ v ∈ range (a + 1), 5 ^ v from
    Nat.sum_divisors_prime_pow (f := fun i => i) (by decide : Nat.Prime 5)]
  induction a with
  | zero => decide
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

private lemma concludeBand {B K L S M W A C U P : ℕ}
    (rel : B * M = A * C) (cop : A.Coprime C) (cp : 1 < C) (sr : 4 * sig C ≤ 5 * C)
    (eq : M = U * P) (last : bounded W P ∨ K * P + 2 * L ≤ S * U)
    (mx : bounded W U) (step : K * W + 2 * L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : K + 2 * L ≤ wt b)
    (cap : B + 2 * L ≤ 2 * S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2 * A * C + E = sig (A * C) → hits b E)
    (hw : (B * M).Weird) (defi : ∀ d ∈ (B * M).properDivisors, d.Deficient) : False := by
  have np := hw.1.pos
  have mp := Nat.pos_of_mul_pos_left np
  have sub : b ⊆ (B * M).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (sb _ hd) M, np.ne'⟩
  classical
  let family := (B * M).divisors.powerset.filter (fun u => band u L)
  have hmc : b ∈ family := mem_filter.mpr ⟨mem_powerset.mpr sub, hb⟩
  obtain ⟨z, hz, maxz⟩ := exists_max_image family wt ⟨b, hmc⟩
  obtain ⟨hz', bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have closed (x) (hx : x ∣ B * M) (bound : x + 2 * L ≤ wt z) : x ∈ z := by
    by_contra hnz
    have hxi : x ∈ (B * M).divisors := Nat.mem_divisors.mpr ⟨hx, np.ne'⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub), add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx np
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have full := extendLarge closed (wi.trans (maxz b hmc)) step ds cert eq mx last mp
  have abundant : B * M < wt (B * M).properDivisors := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le abundant.le
  have he : 2 * A * C + E = sig (A * C) := by
    unfold sig; rw [mul_assoc, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop] at val
  have defA := sig_def np cp (show A * C ∣ B * M by rw [rel]) defi
  have upper : 2 * E ≤ B * M := by
    have v1 := Nat.mul_le_mul_right (4 * sig C) defA.le
    have v2 := Nat.mul_le_mul_left (2 * A) sr
    rw [← mul_assoc, mul_comm (sig A) 4, mul_assoc] at v1
    rw [← mul_assoc (2 * A) 5 C, show 2 * A * 5 = 10 * A by ring, mul_assoc 10 A C] at v2
    rw [mul_assoc] at val
    omega
  have hcap := Nat.mul_le_mul_right M cap
  rw [add_mul, mul_assoc, mul_assoc] at hcap
  have lm := Nat.mul_le_mul_left L (show 1 ≤ M from mp)
  rw [mul_one] at lm
  have rep : ∃ w ⊆ (B * M).divisors, wt w = E := by
    by_cases big : L ≤ E
    · obtain ⟨w, hw', e⟩ := bz E big (by omega)
      exact ⟨w, hw'.trans hsub, e⟩
    · obtain ⟨w, hw', e⟩ := small E (by omega) (by omega) he
      exact ⟨w, hw'.trans sub, e⟩
  obtain ⟨w, hw', e⟩ := rep
  have sp : w ⊆ (B * M).properDivisors := by
    intro x hx
    apply Nat.mem_properDivisors.mpr
    have le : x ≤ wt w := single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le _) hx
    exact ⟨(Nat.mem_divisors.mp (hw' hx)).1, by omega⟩
  apply hw.2
  refine ⟨np, (B * M).properDivisors \ w, sdiff_subset, ?_⟩
  have eq := sum_sdiff (f := fun i => i) sp
  unfold wt at e hE
  omega

private def seed : Finset ℕ := {1, 3, 5, 9, 15, 25, 37, 45, 47, 53}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 37 := by
  intro i lo hi
  change i + 37 ≤ 240 at hi
  have top : i ≤ 203 := by omega
  interval_cases i
  · exact ⟨{3,9,25}, by decide, by decide⟩
  · exact ⟨{1,3,9,25}, by decide, by decide⟩
  · exact ⟨{5,9,25}, by decide, by decide⟩
  · exact ⟨{1,5,9,25}, by decide, by decide⟩
  · exact ⟨{1,15,25}, by decide, by decide⟩
  · exact ⟨{3,5,9,25}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,25}, by decide, by decide⟩
  · exact ⟨{1,3,15,25}, by decide, by decide⟩
  · exact ⟨{5,15,25}, by decide, by decide⟩
  · exact ⟨{1,5,15,25}, by decide, by decide⟩
  · exact ⟨{1,9,37}, by decide, by decide⟩
  · exact ⟨{3,5,15,25}, by decide, by decide⟩
  · exact ⟨{1,3,5,15,25}, by decide, by decide⟩
  · exact ⟨{1,9,15,25}, by decide, by decide⟩
  · exact ⟨{5,9,37}, by decide, by decide⟩
  · exact ⟨{3,9,15,25}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,25}, by decide, by decide⟩
  · exact ⟨{5,9,15,25}, by decide, by decide⟩
  · exact ⟨{1,5,9,15,25}, by decide, by decide⟩
  · exact ⟨{1,3,15,37}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,25}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,25}, by decide, by decide⟩
  · exact ⟨{5,9,45}, by decide, by decide⟩
  · exact ⟨{3,5,15,37}, by decide, by decide⟩
  · exact ⟨{1,3,5,15,37}, by decide, by decide⟩
  · exact ⟨{1,9,15,37}, by decide, by decide⟩
  · exact ⟨{1,25,37}, by decide, by decide⟩
  · exact ⟨{3,9,15,37}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,37}, by decide, by decide⟩
  · exact ⟨{5,9,15,37}, by decide, by decide⟩
  · exact ⟨{1,5,9,15,37}, by decide, by decide⟩
  · exact ⟨{1,5,25,37}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,37}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,37}, by decide, by decide⟩
  · exact ⟨{1,3,5,25,37}, by decide, by decide⟩
  · exact ⟨{1,9,25,37}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,45}, by decide, by decide⟩
  · exact ⟨{3,9,25,37}, by decide, by decide⟩
  · exact ⟨{1,3,9,25,37}, by decide, by decide⟩
  · exact ⟨{5,9,25,37}, by decide, by decide⟩
  · exact ⟨{1,5,9,25,37}, by decide, by decide⟩
  · exact ⟨{1,15,25,37}, by decide, by decide⟩
  · exact ⟨{3,5,9,25,37}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,25,37}, by decide, by decide⟩
  · exact ⟨{1,3,15,25,37}, by decide, by decide⟩
  · exact ⟨{5,15,25,37}, by decide, by decide⟩
  · exact ⟨{1,5,15,25,37}, by decide, by decide⟩
  · exact ⟨{5,9,25,45}, by decide, by decide⟩
  · exact ⟨{3,5,15,25,37}, by decide, by decide⟩
  · exact ⟨{1,3,5,15,25,37}, by decide, by decide⟩
  · exact ⟨{1,9,15,25,37}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,25,45}, by decide, by decide⟩
  · exact ⟨{3,9,15,25,37}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,25,37}, by decide, by decide⟩
  · exact ⟨{5,9,15,25,37}, by decide, by decide⟩
  · exact ⟨{1,5,9,15,25,37}, by decide, by decide⟩
  · exact ⟨{3,5,15,25,45}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,25,37}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,25,37}, by decide, by decide⟩
  · exact ⟨{5,9,37,45}, by decide, by decide⟩
  · exact ⟨{3,9,15,25,45}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,25,45}, by decide, by decide⟩
  · exact ⟨{5,9,15,25,45}, by decide, by decide⟩
  · exact ⟨{1,5,9,15,25,45}, by decide, by decide⟩
  · exact ⟨{1,3,15,37,45}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,25,45}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,25,45}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,25,47}, by decide, by decide⟩
  · exact ⟨{3,5,15,37,45}, by decide, by decide⟩
  · exact ⟨{1,3,5,15,37,45}, by decide, by decide⟩
  · exact ⟨{1,9,15,37,45}, by decide, by decide⟩
  · exact ⟨{1,25,37,45}, by decide, by decide⟩
  · exact ⟨{3,9,15,37,45}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,37,45}, by decide, by decide⟩
  · exact ⟨{5,9,15,37,45}, by decide, by decide⟩
  · exact ⟨{1,5,9,15,37,45}, by decide, by decide⟩
  · exact ⟨{1,5,25,37,45}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,37,45}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,37,45}, by decide, by decide⟩
  · exact ⟨{1,3,5,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,9,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,3,5,25,37,47}, by decide, by decide⟩
  · exact ⟨{3,9,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,3,9,25,37,45}, by decide, by decide⟩
  · exact ⟨{5,9,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,5,9,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{3,5,9,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,3,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{5,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,5,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{5,15,25,37,47}, by decide, by decide⟩
  · exact ⟨{3,5,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,3,5,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,9,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,3,5,15,25,37,47}, by decide, by decide⟩
  · exact ⟨{3,9,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{5,9,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,5,9,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{5,9,15,25,37,47}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,25,37,45}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,25,37,47}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,25,37,47}, by decide, by decide⟩
  · exact ⟨{5,9,37,45,47}, by decide, by decide⟩
  · exact ⟨{3,9,15,25,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,25,45,47}, by decide, by decide⟩
  · exact ⟨{5,9,15,25,45,47}, by decide, by decide⟩
  · exact ⟨{1,5,9,15,25,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,15,37,45,47}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,25,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,25,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,25,45,53}, by decide, by decide⟩
  · exact ⟨{3,5,15,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,5,15,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,9,15,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{3,9,15,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,37,45,47}, by decide, by decide⟩
  · exact ⟨{5,9,15,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,5,9,15,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,5,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,5,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,9,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,5,9,15,37,45,53}, by decide, by decide⟩
  · exact ⟨{3,9,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,9,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{5,9,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,5,9,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{3,5,9,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{5,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,5,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,15,25,37,45,53}, by decide, by decide⟩
  · exact ⟨{3,5,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,5,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,9,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{5,15,25,37,45,53}, by decide, by decide⟩
  · exact ⟨{3,9,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{5,9,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,5,9,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,9,15,25,37,45,53}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,25,37,45,47}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,25,37,45,53}, by decide, by decide⟩
  · exact ⟨{5,9,15,25,37,45,53}, by decide, by decide⟩
  · exact ⟨{1,5,9,15,25,37,45,53}, by decide, by decide⟩
  · exact ⟨{5,9,15,25,37,47,53}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,25,37,45,53}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,25,37,45,53}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,25,37,47,53}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,25,37,47,53}, by decide, by decide⟩
  · exact ⟨{5,9,37,45,47,53}, by decide, by decide⟩
  · exact ⟨{3,9,15,25,45,47,53}, by decide, by decide⟩
  · exact ⟨{1,3,9,15,25,45,47,53}, by decide, by decide⟩
  · exact ⟨{5,9,15,25,45,47,53}, by decide, by decide⟩
  · exact ⟨{1,5,9,15,25,45,47,53}, by decide, by decide⟩
  · exact ⟨{1,3,15,37,45,47,53}, by decide, by decide⟩
  · exact ⟨{3,5,9,15,25,45,47,53}, by decide, by decide⟩
  · exact ⟨{1,3,5,9,15,25,45,47,53}, by decide, by decide⟩

private def coins : List ℕ := [1, 3, 5, 9, 15, 25, 37, 45, 47, 53, 75, 111, 141, 159, 185, 225, 235, 265, 333, 423, 477, 555, 705, 795, 925, 1175, 1325, 1665, 1739, 1961, 2115, 2385, 2491, 2775, 3525, 3975, 5217, 5883, 7473, 8325, 8695, 9805, 10575, 11925, 12455, 15651, 17649, 22419, 26085, 29415, 37365, 43475, 49025, 62275, 78255, 88245, 92167, 112095, 130425, 147075, 186825, 276501, 391275, 441225, 460835, 560475, 829503, 1382505, 2304175, 4147515]
set_option maxRecDepth 6000 in
private lemma cert : testChain 20737575 47 37 12043788 0 0 coins := by decide

private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => geo r k + r ^ (k + 1)

private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q ^ a) = geo q a := by
  rw [show sig (q ^ a) = ∑ v ∈ range (a + 1), q ^ v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ, ih, geo]

private lemma sig_dvd_mul_left {x y : ℕ} (h : x.Coprime y) : sig x ∣ sig (x * y) := by
  rw [sig_mul h]
  exact dvd_mul_right _ _

private lemma sig_37_47_53_small {a b c f p0 p1 p2 p3 a0 a1 a2 a3 E : ℕ}
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (O0 : Odd p0) (O1 : Odd p1) (O2 : Odd p2) (O3 : Odd p3)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (hp0 : 59 ≤ p0) (hp1 : 61 ≤ p1) (hp2 : 67 ≤ p2) (hp3 : 71 ≤ p3)
    (ha0 : 1 ≤ a0) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hn : 20737575 * (5 ^ a * 37 ^ b * 47 ^ c * 53 ^ f * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) < 10 ^ 21)
    (hE0 : 0 < E) (hEL : E < 37)
    (he : 2 * (3 ^ 2 * 37 ^ (1 + b) * 47 ^ (1 + c) * 53 ^ (1 + f) * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) * 5 ^ (2 + a)
        + E = sig (3 ^ 2 * 37 ^ (1 + b) * 47 ^ (1 + c) * 53 ^ (1 + f) * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * 5 ^ (2 + a))) :
    hits seed E := by
  let N := 3 ^ 2 * 37 ^ (1 + b) * 47 ^ (1 + c) * 53 ^ (1 + f) * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * 5 ^ (2 + a)
  change 2 * (3 ^ 2 * 37 ^ (1 + b) * 47 ^ (1 + c) * 53 ^ (1 + f) * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) * 5 ^ (2 + a) + E = sig N at he
  have he' : 2 * N + E = sig N := by
    simpa only [N, mul_assoc] using he
  have p0p : 59 ≤ p0 ^ a0 := le_trans hp0 (by simpa using Nat.pow_le_pow_right (by omega) ha0)
  have p1p : 61 ≤ p1 ^ a1 := le_trans hp1 (by simpa using Nat.pow_le_pow_right (by omega) ha1)
  have p2p : 67 ≤ p2 ^ a2 := le_trans hp2 (by simpa using Nat.pow_le_pow_right (by omega) ha2)
  have p3p : 71 ≤ p3 ^ a3 := le_trans hp3 (by simpa using Nat.pow_le_pow_right (by omega) ha3)
  have tail_lb : 17120443 ≤ p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    calc 17120443 = 59 * 61 * 67 * 71 := by decide
      _ ≤ p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul p0p p1p) p2p) p3p
  have cp_primes : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → ∀ e1 e2 : ℕ, (q ^ e1).Coprime (r ^ e2) :=
    fun q r hq hr hne e1 e2 => ((Nat.coprime_primes hq hr).mpr hne).pow e1 e2
  have dvd_sig_37 : sig (37 ^ (1 + b)) ∣ sig N := by
    have hEq : N = 37 ^ (1 + b) * (3 ^ 2 * 47 ^ (1 + c) * 53 ^ (1 + f) * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * 5 ^ (2 + a)) := by
      simp only [N]; ring
    rw [hEq]
    apply sig_dvd_mul_left
    simp only [Nat.coprime_mul_iff_right]
    refine ⟨⟨⟨⟨cp_primes 37 3 (by decide) (by decide) (by decide) _ _,
      cp_primes 37 47 (by decide) (by decide) (by decide) _ _⟩,
      cp_primes 37 53 (by decide) (by decide) (by decide) _ _⟩,
      ⟨⟨⟨cp_primes 37 p0 (by decide) P0 (by omega) _ _,
      cp_primes 37 p1 (by decide) P1 (by omega) _ _⟩,
      cp_primes 37 p2 (by decide) P2 (by omega) _ _⟩,
      cp_primes 37 p3 (by decide) P3 (by omega) _ _⟩⟩,
      cp_primes 37 5 (by decide) (by decide) (by decide) _ _⟩
  have dvd_sig_47 : sig (47 ^ (1 + c)) ∣ sig N := by
    have hEq : N = 47 ^ (1 + c) * (3 ^ 2 * 37 ^ (1 + b) * 53 ^ (1 + f) * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * 5 ^ (2 + a)) := by
      simp only [N]; ring
    rw [hEq]
    apply sig_dvd_mul_left
    simp only [Nat.coprime_mul_iff_right]
    refine ⟨⟨⟨⟨cp_primes 47 3 (by decide) (by decide) (by decide) _ _,
      cp_primes 47 37 (by decide) (by decide) (by decide) _ _⟩,
      cp_primes 47 53 (by decide) (by decide) (by decide) _ _⟩,
      ⟨⟨⟨cp_primes 47 p0 (by decide) P0 (by omega) _ _,
      cp_primes 47 p1 (by decide) P1 (by omega) _ _⟩,
      cp_primes 47 p2 (by decide) P2 (by omega) _ _⟩,
      cp_primes 47 p3 (by decide) P3 (by omega) _ _⟩⟩,
      cp_primes 47 5 (by decide) (by decide) (by decide) _ _⟩
  have dvd_sig_53 : sig (53 ^ (1 + f)) ∣ sig N := by
    have hEq : N = 53 ^ (1 + f) * (3 ^ 2 * 37 ^ (1 + b) * 47 ^ (1 + c) * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * 5 ^ (2 + a)) := by
      simp only [N]; ring
    rw [hEq]
    apply sig_dvd_mul_left
    simp only [Nat.coprime_mul_iff_right]
    refine ⟨⟨⟨⟨cp_primes 53 3 (by decide) (by decide) (by decide) _ _,
      cp_primes 53 37 (by decide) (by decide) (by decide) _ _⟩,
      cp_primes 53 47 (by decide) (by decide) (by decide) _ _⟩,
      ⟨⟨⟨cp_primes 53 p0 (by decide) P0 (by omega) _ _,
      cp_primes 53 p1 (by decide) P1 (by omega) _ _⟩,
      cp_primes 53 p2 (by decide) P2 (by omega) _ _⟩,
      cp_primes 53 p3 (by decide) P3 (by omega) _ _⟩⟩,
      cp_primes 53 5 (by decide) (by decide) (by decide) _ _⟩
  have h_twelve : 12 ∣ sig N → hits seed E := by
    intro h12
    have hsum : 12 ∣ 2 * N + E := he' ▸ h12
    have hodd : Odd N := by
      have o3 : Odd (3 ^ 2) := (by decide : Odd 3).pow
      have o37 : Odd (37 ^ (1 + b)) := (by decide : Odd 37).pow
      have o47 : Odd (47 ^ (1 + c)) := (by decide : Odd 47).pow
      have o53 : Odd (53 ^ (1 + f)) := (by decide : Odd 53).pow
      have o5 : Odd (5 ^ (2 + a)) := (by decide : Odd 5).pow
      exact (((o3.mul o37).mul o47).mul o53 |>.mul (((O0.pow.mul O1.pow).mul O2.pow).mul O3.pow)).mul o5
    have h3 : 3 ∣ N := by
      refine dvd_trans (by decide : 3 ∣ 3 ^ 2) ?_
      simp only [N]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _
    have hNm2 : N % 2 = 1 := Nat.odd_iff.mp hodd
    have hNm3 : N % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
    have hsm : (2 * N + E) % 12 = 0 := Nat.mod_eq_zero_of_dvd hsum
    have Ecases : E = 6 ∨ E = 18 ∨ E = 30 := by omega
    rcases Ecases with rfl | rfl | rfl
    · exact ⟨{1, 5}, by decide, by decide⟩
    · exact ⟨{3, 15}, by decide, by decide⟩
    · exact ⟨{5, 25}, by decide, by decide⟩
  by_cases hc0 : c = 0
  · subst hc0
    exact h_twelve (dvd_trans (by rw [pp (by decide : Nat.Prime 47)]; decide : 12 ∣ sig (47 ^ 1)) dvd_sig_47)
  by_cases hc1 : c = 1
  · subst hc1
    exfalso
    have d37_sig : 37 ∣ sig N :=
      dvd_trans (by rw [pp (by decide : Nat.Prime 47)]; decide : 37 ∣ sig (47 ^ 2)) dvd_sig_47
    have d37_sum : 37 ∣ 2 * N + E := he' ▸ d37_sig
    have d37_N : 37 ∣ N := by
      simp only [N]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 37 (by omega)) _) _) _) _) _
    have d37_E : 37 ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right d37_N 2)).mp d37_sum
    have := Nat.le_of_dvd hE0 d37_E
    omega
  by_cases hc2 : c = 2
  · subst hc2
    exact h_twelve (dvd_trans (by rw [pp (by decide : Nat.Prime 47)]; decide : 12 ∣ sig (47 ^ 3)) dvd_sig_47)
  by_cases hc3 : c = 3
  · subst hc3
    have hb0 : b = 0 := by
      by_contra h
      have h37 : 37 ≤ 37 ^ b := Nat.le_self_pow h 37
      have hp_rest : 37 * 47 ^ 3 ≤ 5 ^ a * 37 ^ b * 47 ^ 3 * 53 ^ f := by
        have h5 : 1 ≤ 5 ^ a := Nat.one_le_pow _ _ (by decide)
        have h53 : 1 ≤ 53 ^ f := Nat.one_le_pow _ _ (by decide)
        calc 37 * 47 ^ 3 = 1 * 37 * 47 ^ 3 * 1 := by ring
          _ ≤ 5 ^ a * 37 ^ b * 47 ^ 3 * 53 ^ f :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 h37) le_rfl) h53
      have : 10 ^ 21 ≤ 20737575 * (5 ^ a * 37 ^ b * 47 ^ 3 * 53 ^ f * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by
        calc 10 ^ 21 ≤ 20737575 * (37 * 47 ^ 3 * 17120443) := by decide
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp_rest tail_lb)
      omega
    have hf0 : f = 0 := by
      by_contra h
      have h53 : 53 ≤ 53 ^ f := Nat.le_self_pow h 53
      have hp_rest : 47 ^ 3 * 53 ≤ 5 ^ a * 37 ^ b * 47 ^ 3 * 53 ^ f := by
        have h5 : 1 ≤ 5 ^ a := Nat.one_le_pow _ _ (by decide)
        have h37 : 1 ≤ 37 ^ b := Nat.one_le_pow _ _ (by decide)
        calc 47 ^ 3 * 53 = 1 * 1 * 47 ^ 3 * 53 := by ring
          _ ≤ 5 ^ a * 37 ^ b * 47 ^ 3 * 53 ^ f :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 h37) le_rfl) h53
      have : 10 ^ 21 ≤ 20737575 * (5 ^ a * 37 ^ b * 47 ^ 3 * 53 ^ f * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by
        calc 10 ^ 21 ≤ 20737575 * (47 ^ 3 * 53 * 17120443) := by decide
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp_rest tail_lb)
      omega
    subst hb0 hf0
    have hEq : N = (37 ^ 1 * 53 ^ 1) * (3 ^ 2 * 47 ^ 4 * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * 5 ^ (2 + a)) := by
      simp only [N]; ring
    have cop_pair : (37 ^ 1 * 53 ^ 1).Coprime (3 ^ 2 * 47 ^ 4 * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * 5 ^ (2 + a)) := by
      have cp_one : ∀ q : ℕ, q.Prime → q ≠ 3 → q ≠ 47 → q ≠ 5 → q < 59 →
          (q ^ 1).Coprime (3 ^ 2 * 47 ^ 4 * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * 5 ^ (2 + a)) := by
        intro q hq h3 h47 h5 hlt
        refine Nat.Coprime.mul_right ?_ (cp_primes q 5 hq (by decide) h5 _ _)
        refine Nat.Coprime.mul_right ?_ ?_
        · exact Nat.Coprime.mul_right (cp_primes q 3 hq (by decide) h3 _ _)
            (cp_primes q 47 hq (by decide) h47 _ _)
        · exact Nat.Coprime.mul_right
            (Nat.Coprime.mul_right
              (Nat.Coprime.mul_right (cp_primes q p0 hq P0 (by omega) _ _)
                (cp_primes q p1 hq P1 (by omega) _ _))
              (cp_primes q p2 hq P2 (by omega) _ _))
            (cp_primes q p3 hq P3 (by omega) _ _)
      exact Nat.Coprime.mul_left
        (cp_one 37 (by decide) (by decide) (by decide) (by decide) (by decide))
        (cp_one 53 (by decide) (by decide) (by decide) (by decide) (by decide))
    have d12 : 12 ∣ sig (37 ^ 1 * 53 ^ 1) := by
      rw [sig_mul (cp_primes 37 53 (by decide) (by decide) (by decide) _ _),
        pp (by decide : Nat.Prime 37), pp (by decide : Nat.Prime 53)]
      decide
    exact h_twelve (hEq ▸ dvd_trans d12 (sig_dvd_mul_left cop_pair))
  · exfalso
    have hc4 : 4 ≤ c := by omega
    have h47 : 47 ^ 4 ≤ 47 ^ c := Nat.pow_le_pow_right (by decide) hc4
    have hp_rest : 47 ^ 4 ≤ 5 ^ a * 37 ^ b * 47 ^ c * 53 ^ f := by
      have h5 : 1 ≤ 5 ^ a := Nat.one_le_pow _ _ (by decide)
      have h37 : 1 ≤ 37 ^ b := Nat.one_le_pow _ _ (by decide)
      have h53 : 1 ≤ 53 ^ f := Nat.one_le_pow _ _ (by decide)
      calc 47 ^ 4 = 1 * 1 * 47 ^ 4 * 1 := by ring
        _ ≤ 5 ^ a * 37 ^ b * 47 ^ c * 53 ^ f :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 h37) h47) h53
    have : 10 ^ 21 ≤ 20737575 * (5 ^ a * 37 ^ b * 47 ^ c * 53 ^ f * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by
      calc 10 ^ 21 ≤ 20737575 * (47 ^ 4 * 17120443) := by decide
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp_rest tail_lb)
    omega

private lemma closes_37_47_53 :
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 2, true), (5, 2, false), (37, 1, false), (47, 1, false), (53, 1, false)] xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) 55) ∧ ys.length = 4 →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ht hpw
  obtain ⟨s0, ht, hl0⟩ := ht
  obtain ⟨⟨v0, e0⟩, _, ⟨_, rfl, _, g0⟩, s1, rfl⟩ := List.forall₂_cons_left_iff.mp s0
  obtain ⟨⟨v1, e1⟩, _, ⟨_, rfl, h1, _⟩, s2, rfl⟩ := List.forall₂_cons_left_iff.mp s1
  obtain ⟨⟨v2, e2⟩, _, ⟨_, rfl, h2, _⟩, s3, rfl⟩ := List.forall₂_cons_left_iff.mp s2
  obtain ⟨⟨v3, e3⟩, _, ⟨_, rfl, h3, _⟩, s4, rfl⟩ := List.forall₂_cons_left_iff.mp s3
  obtain ⟨⟨v4, e4⟩, _, ⟨_, rfl, h4, _⟩, s5, rfl⟩ := List.forall₂_cons_left_iff.mp s4
  obtain rfl := List.forall₂_nil_left_iff.mp s5
  obtain ⟨⟨p0, a0⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p1, a1⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨p2, a2⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨p3, a3⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨l0, _, P0, O0, u0, l1, _, P1, O1, u1, l2, _, P2, O2, u2, l3, _, P3, O3, u3, _⟩
  have eq0 : 2 = e0 := g0 rfl
  subst e0
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le h4
  intro n hn hw hd
  have en : n = 20737575 * (5 ^ a * 37 ^ b * 47 ^ c * 53 ^ f * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by
    simp [n, pow_add]; ring
  rw [en] at hn hw hd
  have hp0_ge : 59 ≤ p0 := by
    by_contra h
    have : ∀ q : Fin 59, 55 ≤ q.val → q.val.Prime → False := by decide
    exact this ⟨p0, Nat.lt_of_not_ge h⟩ l0 P0
  have hp1_ge : 61 ≤ p1 := by omega
  have hp2_ge : 67 ≤ p2 := by
    by_contra h
    have : ∀ q : Fin 67, 63 ≤ q.val → q.val.Prime → False := by decide
    have h63 : 63 ≤ p2 := by omega
    exact this ⟨p2, Nat.lt_of_not_ge h⟩ h63 P2
  have hp3_ge : 71 ≤ p3 := by
    by_contra h
    have : ∀ q : Fin 71, 69 ≤ q.val → q.val.Prime → False := by decide
    have h69 : 69 ≤ p3 := by omega
    exact this ⟨p3, Nat.lt_of_not_ge h⟩ h69 P3
  have p2_le : p2 ≤ 200000 := by
    by_contra h
    have p2_gt : 200001 ≤ p2 := by omega
    have p3_gt : 200001 ≤ p3 := by omega
    have lb0 : 59 ≤ p0 ^ a0 := le_trans hp0_ge (by simpa using Nat.pow_le_pow_right (by omega) u0)
    have lb1 : 61 ≤ p1 ^ a1 := le_trans hp1_ge (by simpa using Nat.pow_le_pow_right (by omega) u1)
    have lb2 : 200001 ≤ p2 ^ a2 := le_trans p2_gt (by simpa using Nat.pow_le_pow_right (by omega) u2)
    have lb3 : 200001 ≤ p3 ^ a3 := le_trans p3_gt (by simpa using Nat.pow_le_pow_right (by omega) u3)
    have hprod : 10 ^ 21 ≤ 20737575 * (5 ^ a * 37 ^ b * 47 ^ c * 53 ^ f * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by
      have hp_rest : 1 ≤ 5 ^ a * 37 ^ b * 47 ^ c * 53 ^ f := by
        calc 1 = 1 * 1 * 1 * 1 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide)))
            (Nat.one_le_pow _ _ (by decide))) (Nat.one_le_pow _ _ (by decide))
      calc 10 ^ 21 ≤ 20737575 * (1 * (59 * 61 * 200001 * 200001)) := by decide
        _ ≤ 20737575 * (5 ^ a * 37 ^ b * 47 ^ c * 53 ^ f * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hp_rest
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lb0 lb1) lb2) lb3))
    omega
  have hp0_le : p0 ≤ 200000 := by omega
  have hp1_le : p1 ≤ 200000 := by omega
  let M := 5 ^ a * 37 ^ b * 47 ^ c * 53 ^ f * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
  let U := 5 ^ a * 37 ^ b * 47 ^ c * 53 ^ f * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2)
  let P := p3 ^ a3
  let A := 3 ^ 2 * 37 ^ (1 + b) * 47 ^ (1 + c) * 53 ^ (1 + f) * (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
  let C := 5 ^ (2 + a)
  have hrel : 20737575 * M = A * C := by simp only [M, A, C, pow_add]; ring
  have hcop : A.Coprime C := by
    apply Nat.Coprime.pow_right
    have cop5 : ∀ q : ℕ, q.Prime → 5 ≠ q → q.Coprime 5 := fun q hq hne =>
      (Nat.coprime_primes hq (by decide : Nat.Prime 5)).mpr hne.symm
    simp only [A, Nat.coprime_mul_iff_left]
    refine ⟨⟨⟨⟨(cop5 3 (by decide) (by decide)).pow_left _,
      (cop5 37 (by decide) (by decide)).pow_left _⟩,
      (cop5 47 (by decide) (by decide)).pow_left _⟩,
      (cop5 53 (by decide) (by decide)).pow_left _⟩,
      ⟨⟨⟨(cop5 p0 P0 (by omega)).pow_left _,
      (cop5 p1 P1 (by omega)).pow_left _⟩,
      (cop5 p2 P2 (by omega)).pow_left _⟩,
      (cop5 p3 P3 (by omega)).pow_left _⟩⟩
  have hcp : 1 < C := by
    calc 1 < 5 ^ 2 := by decide
      _ ≤ 5 ^ (2 + a) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmx : bounded 200000 U :=
    bound_prod
      (bound_prod (bound_prod (bound_prod (bound_pwr (by decide) (by decide) a)
        (bound_pwr (by decide) (by decide) b))
        (bound_pwr (by decide) (by decide) c))
        (bound_pwr (by decide) (by decide) f))
      (bound_prod (bound_prod (bound_pwr P0 hp0_le a0) (bound_pwr P1 hp1_le a1))
        (bound_pwr P2 p2_le a2))
  have hlast : bounded 200000 P ∨ 47 * P + 2 * 37 ≤ 12043788 * U := by
    by_cases h : p3 ≤ 200000
    · exact Or.inl (bound_pwr P3 h a3)
    · right
      have lb0 : 59 ≤ p0 ^ a0 := le_trans hp0_ge (by simpa using Nat.pow_le_pow_right (by omega) u0)
      have lb1 : 61 ≤ p1 ^ a1 := le_trans hp1_ge (by simpa using Nat.pow_le_pow_right (by omega) u1)
      have lb2 : 67 ≤ p2 ^ a2 := le_trans hp2_ge (by simpa using Nat.pow_le_pow_right (by omega) u2)
      have hp_rest : 1 ≤ 5 ^ a * 37 ^ b * 47 ^ c * 53 ^ f := by
        calc 1 = 1 * 1 * 1 * 1 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide)))
            (Nat.one_le_pow _ _ (by decide))) (Nat.one_le_pow _ _ (by decide))
      have u_lb : 241133 ≤ U := by
        calc 241133 = 1 * (59 * 61 * 67) := by decide
          _ ≤ U := Nat.mul_le_mul hp_rest (Nat.mul_le_mul (Nat.mul_le_mul lb0 lb1) lb2)
      have p_ub : 20737575 * 241133 * P < 10 ^ 21 := by
        calc 20737575 * 241133 * P ≤ 20737575 * U * P := Nat.mul_le_mul_right P (Nat.mul_le_mul_left _ u_lb)
          _ = 20737575 * M := by simp only [M, U, P]; ring
          _ < 10 ^ 21 := hn
      have p_le : P ≤ 200000000 := by
        by_contra hc
        have : 10 ^ 21 ≤ 20737575 * 241133 * P := by
          calc 10 ^ 21 ≤ 20737575 * 241133 * 200000001 := by decide
            _ ≤ 20737575 * 241133 * P := Nat.mul_le_mul_left _ (by omega)
        omega
      calc 47 * P + 2 * 37 ≤ 47 * 200000000 + 2 * 37 := by omega
        _ ≤ 12043788 * 241133 := by decide
        _ ≤ 12043788 * U := Nat.mul_le_mul_left _ u_lb
  exact concludeBand (B := 20737575) (K := 47) (L := 37) (S := 12043788) (W := 200000)
    hrel hcop hcp (powFive (2 + a)) (by simp only [M, U, P]; ring) hlast hmx (by decide)
    coins cert seed (by decide) first (by decide) (by decide)
    (fun E hE0 hEL he => sig_37_47_53_small P0 P1 P2 P3 O0 O1 O2 O3
      (by omega) (by omega) (by omega) hp0_ge hp1_ge hp2_ge hp3_ge u0 u1 u2 u3 hn hE0 hEL he)
    hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h xs ys data
  obtain ⟨hx, hy, hn⟩ := data
  obtain ⟨h31, h39, h37_41, h37_43, h37_49, h37_47⟩ := h
  cases ys with
  | nil => simp at hn
  | cons z zs =>
    obtain ⟨hle, hgt, hp, ho, he, ht⟩ := hy
    by_cases large : 39 ≤ z.1
    · exact h39 xs (z :: zs) ⟨hx, ⟨large, hgt, hp, ho, he, ht⟩, hn⟩
    have cases1 : ∀ p : Fin 39, 31 ≤ p.val → p.val.Prime → p.val = 31 ∨ p.val = 37 := by
      decide
    have len1 : zs.length = 6 := Nat.succ.inj hn
    rcases cases1 ⟨z.1, Nat.lt_of_not_ge large⟩ hle hp with hz | hz
    · change z.1 = 31 at hz
      rw [hz] at ht
      have pre := h31 (xs ++ [z]) zs
        ⟨List.rel_append hx (.cons ⟨hp, hz.symm, he, by simp⟩ .nil), ht, len1⟩
      rw [List.append_assoc, List.singleton_append] at pre
      exact pre
    · change z.1 = 37 at hz
      rw [hz] at ht
      cases zs with
      | nil => simp at len1
      | cons w ws =>
        obtain ⟨wle, wgt, wp, wo, we, wt⟩ := ht
        by_cases wlarge : 49 ≤ w.1
        · have pre := h37_49 (xs ++ [z]) (w :: ws)
            ⟨List.rel_append hx (.cons ⟨hp, hz.symm, he, by simp⟩ .nil),
              ⟨wlarge, wgt, wp, wo, we, wt⟩, len1⟩
          rw [List.append_assoc, List.singleton_append] at pre
          exact pre
        have cases2 : ∀ p : Fin 49, 39 ≤ p.val → p.val.Prime →
            p.val = 41 ∨ p.val = 43 ∨ p.val = 47 := by
          decide
        have len2 : ws.length = 5 := Nat.succ.inj len1
        have hxz : List.Forall₂ (fun s x =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
            [(3, 2, true), (5, 2, false), (37, 1, false)] (xs ++ [z]) :=
          List.rel_append hx (.cons ⟨hp, hz.symm, he, by simp⟩ .nil)
        rcases cases2 ⟨w.1, Nat.lt_of_not_ge wlarge⟩ wle wp with hw | hw | hw
        · change w.1 = 41 at hw
          rw [hw] at wt
          have pre := h37_41 ((xs ++ [z]) ++ [w]) ws
            ⟨List.rel_append hxz (.cons ⟨wp, hw.symm, we, by simp⟩ .nil), wt, len2⟩
          simp only [List.append_assoc, List.singleton_append] at pre
          exact pre
        · change w.1 = 43 at hw
          rw [hw] at wt
          have pre := h37_43 ((xs ++ [z]) ++ [w]) ws
            ⟨List.rel_append hxz (.cons ⟨wp, hw.symm, we, by simp⟩ .nil), wt, len2⟩
          simp only [List.append_assoc, List.singleton_append] at pre
          exact pre
        · change w.1 = 47 at hw
          rw [hw] at wt
          cases ws with
          | nil => simp at len2
          | cons v vs =>
            obtain ⟨vle, vgt, vp, vo, ve, vt⟩ := wt
            by_cases hv55 : 55 ≤ v.1
            · have pre := h37_47 ((xs ++ [z]) ++ [w]) (v :: vs)
                ⟨List.rel_append hxz (.cons ⟨wp, hw.symm, we, by simp⟩ .nil),
                  ⟨hv55, vgt, vp, vo, ve, vt⟩, len2⟩
              simp only [List.append_assoc, List.singleton_append] at pre
              exact pre
            · have hv53 : v.1 = 53 := by
                have : ∀ p : Fin 55, 49 ≤ p.val → p.val.Prime → p.val = 53 := by decide
                exact this ⟨v.1, Nat.lt_of_not_ge hv55⟩ vle vp
              rw [hv53] at vt
              have len3 : vs.length = 4 := Nat.succ.inj len2
              have hxzw : List.Forall₂ (fun s x =>
                  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
                  [(3, 2, true), (5, 2, false), (37, 1, false), (47, 1, false)]
                  ((xs ++ [z]) ++ [w]) :=
                List.rel_append hxz (.cons ⟨wp, hw.symm, we, by simp⟩ .nil)
              have hxzwv : List.Forall₂ (fun s x =>
                  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
                  [(3, 2, true), (5, 2, false), (37, 1, false), (47, 1, false), (53, 1, false)]
                  (((xs ++ [z]) ++ [w]) ++ [v]) :=
                List.rel_append hxzw (.cons ⟨vp, hv53.symm, ve, by simp⟩ .nil)
              have pre := closes_37_47_53 (((xs ++ [z]) ++ [w]) ++ [v]) vs ⟨hxzwv, vt, len3⟩
              simp only [List.append_assoc, List.singleton_append] at pre
              exact pre
