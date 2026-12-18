import OMAStatements.S_oeis_a394761
import Mathlib

/-!
Sam Chapman conjectured a maximum of eight consecutive singleton runs in OEIS A394761.
AShahver's first disproof (PR #22438, statement #14309) exhibits nine. Here a local
window forces 32 such runs for every possible incoming state. To locate the window,
let M be the lcm of 128 and the products g(g+2) for odd g from 3 to 65. After a
reset at M+g with state 1+M/g, the next addition gives a state whose gcd with
M+g+2 is gcd(M/g,g+2) = g+2. This explains the growing chain of reset divisors.
Three consecutive potential reset times just before M supply a finite entry test.
The prime certificates adapt the Lucas table in PR #123959 (following PR #121585),
using Mathlib binary powers directly. The other two bounds follow from congruences
modulo four and three at a reset shared by consecutive runs.
-/
namespace SingletonRuns
open OMA.S_oeis_a394761
open scoped Pointwise
private lemma binpow {G : Type*} [Monoid G] (n : ℕ) (a : G) : npowBinRec n a = a^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

private lemma listPrimeFactor {q : ℕ} (prime : q.Prime) (fs : List (ℕ × ℕ))
    (known : ∀ x ∈ fs, x.1.Prime)
    (divides : q ∣ (fs.map fun x => x.1 ^ x.2).prod) :
    ∃ x ∈ fs, q = x.1 := by
  induction fs with
  | nil => simp at divides; exact (prime.ne_one divides).elim
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons] at divides
    rcases prime.dvd_mul.mp divides with left | right
    · exact ⟨z, by simp, (Nat.prime_dvd_prime_iff_eq prime
        (known z (by simp))).mp (prime.dvd_of_dvd_pow left)⟩
    · obtain ⟨w, hw, he⟩ := ih (fun x hx => known x (List.mem_cons_of_mem _ hx)) right
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

/-- Each certificate in this finite list has prime factors drawn from smaller
certificates or from primes below 2000, which are tested by trial division. -/
private lemma table_sound (cs : List (ℕ × ℕ × List (ℕ × ℕ)))
    (checked : cs.all (fun row =>
      let p := row.1
      let a := row.2.1
      let fs := row.2.2
      let power := fun e => npowBinRec e (a : ZMod p)
      decide (2 ≤ p) && (decide ((fs.map fun x => x.1 ^ x.2).prod = p-1) &&
        (decide (power (p-1) = 1) && fs.all (fun x =>
          decide (x.1 < p) && ((decide (x.1 < 2000 ∧ x.1.Prime) ||
            (cs.map Prod.fst).contains x.1) && decide (power ((p-1)/x.1) ≠ 1)))))) = true) :
    ∀ p ∈ cs.map Prod.fst, p.Prime := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro mem
    obtain ⟨⟨m, a, fs⟩, hin, eq⟩ := List.mem_map.mp mem
    change m = p at eq
    subst m
    have hrow := List.all_eq_true.mp checked (p,a,fs) hin
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow
    obtain ⟨hp, prod, one, fac⟩ := hrow
    apply lucas_primality p (a : ZMod p)
    · simpa only [binpow] using one
    · intro q hq hdiv
      have known (x) (hx : x ∈ fs) : x.1.Prime := by
        rcases (fac x hx).2.1 with small | earlier
        · exact small.2
        · exact ih _ (fac x hx).1 (List.contains_iff_mem.mp earlier)
      obtain ⟨x,hx,rfl⟩ := listPrimeFactor hq fs known (prod.symm ▸ hdiv)
      simpa only [binpow] using (fac x hx).2.2

private def rows : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (3037, 2, [(2, 2), (3, 1), (11, 1), (23, 1)]),
  (3793, 5, [(2, 4), (3, 1), (79, 1)]),
  (10139, 2, [(2, 1), (37, 1), (137, 1)]),
  (15173, 2, [(2, 2), (3793, 1)]),
  (30389, 2, [(2, 2), (71, 1), (107, 1)]),
  (60779, 2, [(2, 1), (30389, 1)]),
  (102433, 5, [(2, 5), (3, 1), (11, 1), (97, 1)]),
  (121559, 7, [(2, 1), (60779, 1)]),
  (202753, 10, [(2, 11), (3, 2), (11, 1)]),
  (367207, 3, [(2, 1), (3, 1), (7, 2), (1249, 1)]),
  (2086673, 5, [(2, 4), (7, 1), (31, 1), (601, 1)]),
  (2431181, 2, [(2, 2), (5, 1), (121559, 1)]),
  (2433037, 2, [(2, 2), (3, 1), (202753, 1)]),
  (11511001, 7, [(2, 3), (3, 2), (5, 3), (1279, 1)]),
  (36771997, 5, [(2, 2), (3, 1), (1009, 1), (3037, 1)]),
  (359144911, 3, [(2, 1), (3, 2), (5, 1), (263, 1), (15173, 1)]),
  (2010759791, 29, [(2, 1), (5, 1), (13, 1), (151, 1), (102433, 1)]),
  (6627399407, 5, [(2, 1), (29, 1), (47, 1), (2431181, 1)]),
  (954644195009, 3, [(2, 6), (7, 2), (829, 1), (367207, 1)]),
  (74209010465017, 11, [(2, 3), (3, 2), (7, 1), (73, 1), (829, 1), (2433037, 1)]),
  (1444308292362147203, 2, [(2, 1), (359144911, 1), (2010759791, 1)])]

private def M : ℕ := 158423762469778183846522454400

private def factors : Fin 3 → List ℕ
  | 0 => [2, 7, 409, 10139, 36771997, 74209010465017]
  | 1 => [13, 733, 11511001, 1444308292362147203]
  | 2 => [2, 2, 3, 2086673, 6627399407, 954644195009]

private abbrev choices (fs : List ℕ) :=
  (fs.map fun p => ({1,p} : Finset ℕ)).prod

private lemma choices_eq (fs : List ℕ) (h : ∀ p ∈ fs, p.Prime) :
    fs.prod.divisors = choices fs := by
  rw [List.nat_divisors_prod]
  unfold choices
  congr 1
  exact List.map_congr_left fun p hp => (h p hp).divisors

private def step (i s : ℕ) := if s.gcd i = 1 then s+i else i / s.gcd i

private def advance (start seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | j+1 => step (start+j+1) (advance start seed j)

private abbrev Follows (s : ℕ → ℕ) (lo : ℕ) :=
  ∀ i, lo ≤ i → s (i+1) = step (i+1) (s i)

private lemma follow {s : ℕ → ℕ} {lo t : ℕ} (h : Follows s lo) (ht : lo ≤ t) (j : ℕ) :
    s (t+j) = advance t (s t) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, h _ (by omega), advance, ih]

private lemma odd_at_even {a b : ℕ} (h : a.gcd b = 1) (hb : 2 ∣ b) : a % 2 = 1 := by
  by_contra hn
  have ha : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
  have := Nat.dvd_gcd ha hb
  omega

/-- Starting with an even step, the next three steps cannot all be additions. -/
private lemma early_reset {s : ℕ → ℕ} {t : ℕ} (hs : Follows s t) (he : 2 ∣ t+1) :
    ∃ i : Fin 3, s (t+1+i.val) ∣ t+1+i.val := by
  have reset (k : ℕ) (hk : t ≤ k) (hg : (s k).gcd (k+1) ≠ 1) : s (k+1) ∣ k+1 := by
    rw [hs _ hk, step, if_neg hg]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)
  by_cases h0 : (s t).gcd (t+1) = 1
  · by_cases h1 : (s (t+1)).gcd (t+2) = 1
    · refine ⟨2, reset (t+2) (by omega) ?_⟩
      intro h2
      have e0 := odd_at_even h0 he
      have e2 := odd_at_even h2 (by omega)
      rw [hs (t+1) (by omega), step, if_pos h1, hs t le_rfl, step, if_pos h0] at e2
      omega
    · exact ⟨1,reset (t+1) (by omega) h1⟩
  · exact ⟨0,reset t le_rfl h0⟩

private abbrev outcomes := ([1, M+4, (M+3)/3] : List ℕ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma entry {s : ℕ → ℕ} (hs : Follows s (M-15)) : s (M+3) ∈ outcomes := by
  obtain ⟨i,hd⟩ := early_reset hs (by decide)
  let t := M-15+1+i.val
  change s t ∣ t at hd
  have hfac : ∀ j : Fin 3, (factors j).prod = M-15+1+j.val := by decide +kernel
  have hprime : ∀ j : Fin 3, ∀ p ∈ factors j, p.Prime := by
    have certificates := table_sound rows (by decide +kernel)
    have check : ∀ j : Fin 3, (factors j).all (fun p => decide (p<2000 ∧ p.Prime) || (rows.map Prod.fst).contains p) = true := by decide +kernel
    intro j p hp
    have test := List.all_eq_true.mp (check j) p hp
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at test
    exact test.elim And.right (certificates p)
  have mem : s t ∈ choices (factors i) := by
    rw [←choices_eq _ (hprime i), hfac]
    exact Nat.mem_divisors.mpr ⟨hd, by dsimp [t,M]; omega⟩
  have check : ∀ j : Fin 3, ∀ d ∈ choices (factors j),
      advance (M-15+1+j.val) d (17-j.val) ∈ outcomes := by decide +kernel
  have endpt : t + (17-i.val) = M+3 := by dsimp [t,M]; omega
  rw [←endpt, follow hs (by dsimp [t]; omega)]
  exact check i (s t) mem

private abbrev Pattern (s : ℕ → ℕ) (base : ℕ) :=
  ∀ i : Fin 65, ((s (base+i.val)).gcd (base+i.val+1) = 1 ↔ i.val % 2 = 1)

set_option maxRecDepth 4096 in
private lemma force32 {s : ℕ → ℕ} (hs : Follows s (M-15)) :
    ∃ o : Fin 2, Pattern s (M+3+o.val) := by
  have hd := entry hs
  have verify : ∀ d ∈ outcomes, ∃ o : Fin 2, ∀ i : Fin 65,
      (Nat.gcd (advance (M+3) d (o.val+i.val)) (M+3+o.val+i.val+1) = 1 ↔ i.val % 2 = 1) := by
    decide +kernel
  obtain ⟨o,good⟩ := verify _ hd
  refine ⟨o, fun i => ?_⟩
  rw [Nat.add_assoc (M+3) o.val i.val, follow hs (by omega)]
  simpa only [Nat.add_assoc] using good i

theorem repeated32 : ∃ n, (n=M+4 ∨ n=M+5) ∧ Repeated n 1 32 := by
  have hs : Follows state (M-15) := fun n _ => by rw [state]; rfl
  obtain ⟨o,pattern⟩ := force32 hs
  let b := M+3+o.val
  change Pattern state b at pattern
  refine ⟨b+1, by dsimp [b]; omega, ?_⟩
  intro j hj
  have atIndex (i : ℕ) (hi : i < 65) : gcdAt (b+i) = 1 ↔ i%2 = 1 := pattern ⟨i,hi⟩
  refine ⟨by decide, Or.inr ?_, ?_, ?_⟩
  · rw [show b+1+j*(1+1)-1 = b+(2*j) by omega]
    exact fun h => by have := (atIndex (2*j) (by omega)).mp h; omega
  · intro k hk
    rw [show b+1+j*(1+1)+k = b+(2*j+1) by omega]
    exact (atIndex _ (by omega)).mpr (by omega)
  · rw [show b+1+j*(1+1)+1 = b+(2*j+2) by omega]
    exact fun h => by have := (atIndex (2*j+2) (by omega)).mp h; omega

private lemma reset_dvd {u l : ℕ} (h : IsRun u l) : state u ∣ u := by
  cases u with
  | zero => exact dvd_zero _
  | succ u =>
    have hg : gcdAt u ≠ 1 := by simpa using h.2.1
    unfold gcdAt at hg
    rw [state, if_neg hg]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)

private lemma addition {u l : ℕ} (h : IsRun u l) (j : ℕ) (hj : j < l) :
    state (u+j+1) = state (u+j)+(u+j+1) := by
  have e := h.2.2.1 j hj
  unfold gcdAt at e
  rw [state, if_pos e]

private lemma division {u l : ℕ} (h : IsRun u l) :
    state (u+l+1) * gcdAt (u+l) = u+l+1 := by
  have e := h.2.2.2
  unfold gcdAt at e
  rw [state, if_neg e]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_right ..)

private lemma cop {u l : ℕ} (h : IsRun u l) (j p : ℕ) (hj : j<l) (hp : 1<p)
    (hdiv : p ∣ u+j+1) : ¬ p ∣ state (u+j) := by
  intro hd
  have hbad := Nat.dvd_gcd hd hdiv
  change p ∣ gcdAt (u+j) at hbad
  rw [h.2.2.1 j hj, Nat.dvd_one] at hbad
  omega

/-- Two doubletons cannot meet at an index congruent to two modulo four. -/
private lemma double_boundary {u : ℕ} (hu : u%4=3) (h : IsRun u 2) (k : IsRun (u+3) 2) : False := by
  have ho : ¬ 2 ∣ state u := fun e => (show ¬ 2 ∣ u by omega) (e.trans (reset_dvd h))
  have a := addition h 0 (by decide)
  have b := addition h 1 (by decide)
  change state (u+2) = state (u+1)+(u+2) at b
  simp only [Nat.add_zero] at a
  have hd : 2 ∣ gcdAt (u+2) := Nat.dvd_gcd (by omega) (by omega)
  have eqn := division h
  have odd : ¬ 2 ∣ state (u+3) := by
    intro he
    have four := Nat.mul_dvd_mul he hd
    rw [eqn] at four
    omega
  have c := addition k 0 (by decide)
  simp only [Nat.add_zero] at c
  exact cop k 1 2 (by decide) (by decide) (by omega) (by omega)

/-- Two tripletons cannot meet at a multiple of three. -/
private lemma triple_boundary {u : ℕ} (hu : u%3=2) (h : IsRun u 3) (k : IsRun (u+4) 3) : False := by
  have ho : ¬ 3 ∣ state u := fun e => (show ¬ 3 ∣ u by omega) (e.trans (reset_dvd h))
  have a := addition h 0 (by decide)
  have b := addition h 1 (by decide)
  change state (u+2) = state (u+1)+(u+2) at b
  have c := addition h 2 (by decide)
  change state (u+3) = state (u+2)+(u+3) at c
  simp only [Nat.add_zero] at a
  have hd : ¬ 3 ∣ gcdAt (u+3) := fun e => (show ¬ 3 ∣ state (u+3) by omega) (e.trans (Nat.gcd_dvd_left ..))
  have eqn := division h
  have prod : 3 ∣ state (u+4) * gcdAt (u+3) := by rw [eqn]; omega
  have three := ((by decide : Nat.Prime 3).dvd_mul.mp prod).resolve_right hd
  have d := addition k 0 (by decide)
  have e := addition k 1 (by decide)
  change state (u+4+2) = state (u+4+1)+(u+4+2) at e
  change state (u+4+1) = state (u+4)+(u+4+1) at d
  exact cop k 2 3 (by decide) (by decide) (by omega) (by omega)

theorem other_bounds (n : ℕ) : ¬ Repeated n 2 5 ∧ ¬ Repeated n 3 4 := by
  constructor
  · intro h
    let j := (n+1)%4
    have h1 := h j (by dsimp [j]; omega)
    have h2 := h (j+1) (by dsimp [j]; omega)
    apply double_boundary (u := n+j*3) (by dsimp [j]; omega) h1
    simpa only [Nat.add_mul, one_mul, Nat.add_assoc] using h2
  · intro h
    let j := 2-n%3
    have h1 := h j (by dsimp [j]; omega)
    have h2 := h (j+1) (by dsimp [j]; omega)
    apply triple_boundary (u := n+j*4) (by dsimp [j]; omega) h1
    simpa only [Nat.add_mul, one_mul, Nat.add_assoc] using h2

private lemma state_follow : Follows state 0 := fun n _ => by rw [state]; rfl

private def checkpoints := #[4,4096,21845,12288,37449,45511,24576,28672,16384,36864,40960,45056,49152,53248,57344,61440,65536,69632,18432,77824,218453,21504,90112,209351,24576,51200,283989,110592,114688,118784,122880,126976,291271,135168]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 10000000 in
private lemma seed : state 271025 = 338781 := by
  have checks : ∀ i : Fin 33, advance (8192*i.val) checkpoints[i.val]! 8192 = checkpoints[i.val+1]! := by decide +kernel
  have checkpoint_correct (j : ℕ) (hj : j ≤ 33) : state (8192*j) = checkpoints[j]! := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, follow state_follow (Nat.zero_le _), ih (by omega)]; exact checks ⟨j,by omega⟩
  rw [show 271025 = 8192*33+689 by decide, follow state_follow (Nat.zero_le _),checkpoint_correct 33 le_rfl]
  decide +kernel

/-- Both finite upper bounds are attained. -/
theorem attained : Repeated 271026 2 4 ∧ Repeated 0 3 3 := by
  have look (i : ℕ) (hi : 271025 ≤ i) : gcdAt i = (advance 271025 338781 (i-271025)).gcd (i+1) := by
    unfold gcdAt
    conv_lhs => arg 1; rw [← Nat.add_sub_of_le hi, follow state_follow (Nat.zero_le _), seed]
  constructor
  · simp (disch := omega) only [Repeated, IsRun, look]
    decide +kernel
  · unfold Repeated IsRun gcdAt
    decide +kernel

end SingletonRuns

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394761.main) := by
  obtain ⟨n, _, runs⟩ := SingletonRuns.repeated32
  intro h
  exact (h n).1 (fun j hj => runs j (by omega))
