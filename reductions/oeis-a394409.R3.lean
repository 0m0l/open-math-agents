import OMAStatements.S_oeis_a394409
import Mathlib

-- Reduction oeis-a394409.R3
-- Credit: @Cameron-Lyons

/- A394409, after notes 2762772 (ava) and 2985442 (this argument).
Source: https://oeis.org/A394409

An upper bound on how early a large prime multiple can appear converts
a question about composite entries at particular times to the entire
occurrence claim. With K fixed, before q itself occurs, every entry m*q
in a row r with r² ≤ 2*K*q satisfies 2*m*q ≤ r² + o(q).
We prove the effective bound 4*m*q ≤ 2*r² + q, enough to separate the
rows of all the specified multiples of q. No bound on m is assumed.

H1 asks only for the known prefix density result on complete rows.
See ava's theorem prefix_density in A394409Coverage.lean
https://github.com/mk1over137-source/open-math-agents/blob/bc426b30f4218e493b4c59a8ba57cf81acd85f33/A394409Coverage.lean
The excess above the prefix length equals the number of positive gaps
there, by injectivity. H2 is the new open question. In the first
8,006,001 entries, all 2,698 primes in [29218,58014] pass both tests
at K=137. Such a test is finite and does not establish H2. -/

namespace OMA.R_oeis_a394409_R3

open OMA.S_oeis_a394409

/-- Some greedy triangle has only o(s²) values above s(s+1)/2 in
the first s complete rows. T absorbs any finite initial segment. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ → ℕ, a 0 0 = 2 ∧
    (∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c)) ∧
    ∀ P : ℕ, ∃ T : ℕ, ∀ s : ℕ,
      P * (((Finset.range s).biUnion fun i =>
        (Finset.range (i+1)).image (a i)).filter fun v => s*(s+1) < 2*v).card ≤
        s*(s+1) + T

/-- For arbitrarily large primes q, see every k*q for 2 ≤ k ≤ K by
the row with squared index 2*k*q, while q is absent through 2*K*q. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, a 0 0 = 2 →
    (∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c)) →
    ∀ K L : ℕ, 2 ≤ K → ∃ q : ℕ, L < q ∧ q.Prime ∧
      (∀ r c : ℕ, c ≤ r → r*r ≤ 2*K*q → a r c ≠ q) ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ K → ∃ r c : ℕ, c ≤ r ∧ r*r ≤ 2*k*q ∧ a r c = k*q

-- The traversal index lemma is by @survexman.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a394409.R1.lean (via LTS Wiki)

lemma idx_lt_iff {r c s d : ℕ} (hc : c ≤ r) (hd : d ≤ s) :
    s * s + (if s % 2 = 1 then d else s - d) < r * r + (if r % 2 = 1 then c else r - c) ↔
      Earlier r c s d := by
  unfold Earlier
  rcases lt_trichotomy s r with h | h | h
  · have h1 : (s + 1) * (s + 1) ≤ r * r := Nat.mul_le_mul h h
    have h2 : s * s + (if s % 2 = 1 then d else s - d) ≤ s * s + s := by
      split_ifs <;> omega
    have h3 : r * r ≤ r * r + (if r % 2 = 1 then c else r - c) := Nat.le_add_right _ _
    constructor
    · intro _; exact Or.inl h
    · intro _; nlinarith
  · subst h
    split_ifs <;> constructor <;> intro hh <;> (try rcases hh with hh | ⟨_, hh⟩) <;> omega
  · have h1 : (r + 1) * (r + 1) ≤ s * s := Nat.mul_le_mul h h
    have h2 : r * r + (if r % 2 = 1 then c else r - c) ≤ r * r + r := by
      split_ifs <;> omega
    have h3 : s * s ≤ s * s + (if s % 2 = 1 then d else s - d) := Nat.le_add_right _ _
    constructor
    · intro hh; nlinarith
    · rintro (hh | ⟨hh, _⟩) <;> omega

lemma row_unique {a : ℕ → ℕ → ℕ}
    (greedy : ∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c))
    {s d r c : ℕ} (hd : d ≤ s) (hc : c ≤ r) (he : a s d = a r c) : s = r := by
  rcases lt_trichotomy s r with hl | hl | hl
  · exact (show Eligible a r c (a r c) from
      (greedy r c (by omega) hc).1).2.1 s d hd (Or.inl hl) he |>.elim
  · exact hl
  · exact (show Eligible a s d (a s d) from
      (greedy s d (by omega) hd).1).2.1 r c hc (Or.inl hl) he.symm |>.elim

/-- If the positive multiples of b below x already occur, then
their part strictly above t/2 is controlled by the high entries. -/
lemma count_forced {b t x : ℕ} (hb : 0 < b) (V : Finset ℕ)
    (hv : ∀ y, 0 < y → b ∣ y → y < x → y ∈ V) :
    2*x ≤ t + 2*b*((V.filter fun y => t < 2*y).card + 1) := by
  let n := (V.filter fun y => t < 2*y).card
  let u := t / (2*b)
  have hu : 2*b*u ≤ t := Nat.mul_div_le _ _
  have hu' : t < 2*b*(u+1) := Nat.lt_mul_div_succ t (by omega)
  by_contra! bad
  change t + 2*b*(n+1) < 2*x at bad
  let f (i : ℕ) := b*(u+1+i)
  have hsub : (Finset.range (n+1)).image f ⊆ V.filter (fun y => t < 2*y) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hlo : t < 2 * f i := by
      have h := Nat.mul_le_mul_left (2*b) (Nat.le_add_right (u+1) i)
      unfold f
      rw [← mul_assoc]
      exact hu'.trans_le h
    have hhi : f i < x := by
      have h := Nat.mul_le_mul_left (2*b) (show u+1+i ≤ u+(n+1) by omega)
      rw [mul_add (2*b) u (n+1)] at h
      have eq : 2*f i = 2*b*(u+1+i) := by unfold f; rw [mul_assoc]
      omega
    exact Finset.mem_filter.mpr ⟨hv _ (by omega) ⟨_, rfl⟩ hhi, hlo⟩
  have hinj : Function.Injective f := by
    intro i j h
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hb h)
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcount
  exact Nat.not_succ_le_self n hcount

lemma row_room {r K q : ℕ} (hq : 512*(K+1) < q) (hr : r*r ≤ 2*K*q) :
    4*(3*r+2) < q := by
  have hh := Nat.mul_lt_mul_of_pos_right hq (show 0 < q by omega)
  by_contra! he
  have h : q ≤ 16*r := by omega
  nlinarith only [hh, hr, Nat.mul_le_mul h h, hq]

/-- The cofactor may be unbounded at entry. First truncate it at
K+1, prove the bound for that truncation, then rule out truncation. -/
lemma bound_cofactor {m K q F h r : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hr : r*r ≤ 2*K*q) (hroom : 4*(3*r+2) < q)
    (hsmall : 8*(K+1)*F*(h+1) < q)
    (hcount : 2*(m*q) ≤ (r+1)*(r+2) + 2*(m*F)*(h+1)) :
    m ≤ K ∧ 4*(m*q) ≤ 2*(r*r)+q := by
  let u := min m (K+1)
  have hu : u ≤ m := min_le_left _ _
  have hu' : u ≤ K+1 := min_le_right _ _
  have htrunc : 2*(u*q) ≤ (r+1)*(r+2) + 2*(u*F)*(h+1) := by
    apply le_of_mul_le_mul_left _ hm
    have h1 := Nat.mul_le_mul_left u hcount
    have h2 := Nat.mul_le_mul_right ((r+1)*(r+2)) hu
    linarith only [h1, h2]
  have hsmall' : 8*u*F*(h+1) < q := by
    apply lt_of_le_of_lt _ hsmall
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hu'))
  have hub : 4*(u*q) ≤ 2*(r*r)+q := by
    linarith only [htrunc, hroom, hsmall']
  have hmk : m ≤ K := by
    by_contra! h
    have heq : u = K+1 := min_eq_right (by omega)
    rw [heq] at hub
    linarith only [hr, hub, hq]
  exact ⟨hmk, by simpa only [u, min_eq_left (by omega : m ≤ K+1)] using hub⟩


lemma occurs_earlier {a : ℕ → ℕ → ℕ} {r c v : ℕ}
    (hr : IsLeast {x | Eligible a r c x} (a r c))
    (hv : 0 < v) (hlt : v < a r c)
    (h : ∀ i j : ℕ, j ≤ i → Earlier r c i j → UpperOrSideNeighbor r c i j →
       1 < Nat.gcd v (a i j)) :
    ∃ i j, j ≤ i ∧ Earlier r c i j ∧ a i j = v := by
  by_contra! bad
  have he : Eligible a r c v := ⟨hv, fun i j hj hij => bad i j hj hij, h⟩
  exact (Nat.not_le.mpr hlt) (hr.2 he)

lemma drop_prime {m q y : ℕ} (prime : q.Prime) (hm : 0 < m)
    (h : 1 < Nat.gcd (m*q) y) (hy : ¬ q ∣ y) : 1 < Nat.gcd m y := by
  by_contra! hle
  have hcop : Nat.Coprime m y := Nat.le_antisymm hle (Nat.gcd_pos_of_pos_left _ hm)
  have h1 : Nat.Coprime (m*q) y :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop, prime.coprime_iff_not_dvd.mpr hy⟩
  exact (ne_of_gt h) h1

lemma share_multiple {d x y : ℕ} (hx : 0 < x) (hd : 1 < d)
    (hdx : d ∣ x) (hdy : d ∣ y) : 1 < Nat.gcd x y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hdx hdy))

/-- Use the small number of high entries at this completed row. -/
lemma row_excess {r q K F h T : ℕ} (hr : r*r ≤ 2*K*q)
    (hsize : 512*(K+1) < q) (hbig : 8*(K+1)*F*(2*K+2) + T < q)
    (hh : 8*(K+1)*F*(2*K+2)*h ≤ (r+1)*(r+2)+T) :
    8*(K+1)*F*(h+1) < q := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2*K+2)
  have hroom := row_room hsize hr
  linarith only [hroom, hbig, hr, hh]

/-- At a fixed scale K, all q-multiples have bounded cofactor and
cannot arrive much earlier than their magnitude suggests. -/
lemma speed {a : ℕ → ℕ → ℕ} (root : a 0 0 = 2)
    (greedy : ∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c))
    {K q T : ℕ}
    (small : ∀ s : ℕ,
      8*(K+1)*Nat.factorial K*(2*K+2) *
      (((Finset.range s).biUnion fun i =>
        (Finset.range (i+1)).image (a i)).filter fun v => s*(s+1) < 2*v).card ≤
        s*(s+1) + T)
    (hq : q.Prime) (hsize : 512*(K+1) < q)
    (hbig : 8*(K+1)*Nat.factorial K*(2*K+2) + T < q)
    (absent : ∀ r c : ℕ, c ≤ r → r*r ≤ 2*K*q → a r c ≠ q)
    {r c m : ℕ} (hc : c ≤ r) (hr : r*r ≤ 2*K*q) (he : a r c = m*q) :
    2 ≤ m ∧ m ≤ K ∧ 4*(m*q) ≤ 2*(r*r)+q := by
  let rank (s d : ℕ) := s*s + (if s % 2 = 1 then d else s-d)
  suffices aux : ∀ b r c m : ℕ, rank r c < b → c ≤ r → r*r ≤ 2*K*q →
      a r c = m*q → 2 ≤ m ∧ m ≤ K ∧ 4*(m*q) ≤ 2*(r*r)+q from
    aux _ r c m (Nat.lt_succ_self _) hc hr he
  intro b
  induction b with
  | zero => intro r c m h; omega
  | succ b ih =>
    intro r c m hb hc hr he
    have hp : 0 < r := by
      by_contra! hz
      have er : r = 0 := by omega
      have ec : c = 0 := by omega
      rw [er, ec, root] at he
      have h1 : q ∣ 2 := ⟨m, by rw [he, Nat.mul_comm]⟩
      have h2 := Nat.le_of_dvd (by decide : 0 < 2) h1
      omega
    have least := greedy r c hp hc
    have good : Eligible a r c (a r c) := least.1
    rw [he] at good
    have hm : 0 < m := Nat.pos_of_mul_pos_right good.1
    have hm2 : 2 ≤ m := by
      by_contra! hh
      have h : m = 1 := by omega
      rw [h, one_mul] at he
      exact absent r c hc hr he
    let V := (Finset.range (r+1)).biUnion fun i => (Finset.range (i+1)).image (a i)
    have force : ∀ y, 0 < y → m*Nat.factorial K ∣ y → y < m*q → y ∈ V := by
      intro y hy hdy hlt
      have adj : ∀ i j : ℕ, j ≤ i → Earlier r c i j → UpperOrSideNeighbor r c i j →
          1 < Nat.gcd y (a i j) := by
        intro i j hj hij hadj
        by_cases hd : q ∣ a i j
        · obtain ⟨k, hk⟩ := hd
          rw [Nat.mul_comm] at hk
          have hrow : i ≤ r := by unfold Earlier at hij; omega
          have hidx : rank i j < rank r c := (idx_lt_iff hc hj).2 hij
          obtain ⟨h2, hK, _⟩ := ih i j k (by omega) hj
            ((Nat.mul_le_mul hrow hrow).trans hr) hk
          have hk' : k ∣ Nat.factorial K := Nat.dvd_factorial (by omega) hK
          exact share_multiple hy h2
            (hk'.trans ((dvd_mul_left _ m).trans hdy)) (by rw [hk]; exact dvd_mul_right _ q)
        · have hg := drop_prime hq hm (good.2.2 i j hj hij hadj) hd
          exact share_multiple hy hg
            ((Nat.gcd_dvd_left _ _).trans ((dvd_mul_right _ _).trans hdy))
            (Nat.gcd_dvd_right _ _)
      obtain ⟨i, j, hj, hij, hyij⟩ := occurs_earlier least hy (by rwa [he]) adj
      have hir : i < r+1 := by unfold Earlier at hij; omega
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hir,
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hyij⟩⟩
    have ex := row_excess hr hsize hbig (small (r+1))
    have hc' := count_forced (t := (r+1)*(r+2))
      (Nat.mul_pos hm (Nat.factorial_pos K)) V force
    exact ⟨hm2, bound_cofactor hm hq.pos hr (row_room hsize hr) ex hc'⟩


/-- Different cofactors at the specified times cannot be neighbors. -/
lemma separate {r i k K q : ℕ} (hs : 512*(K+1) < q)
    (hscale : r*r ≤ 2*K*q)
    (hfast : 4*(K*q) ≤ 2*(r*r)+q) (hearly : i*i ≤ 2*k*q)
    (hneigh : r ≤ i+1) : K ≤ k := by
  by_contra! hl
  have hroom := row_room hs hscale
  have hrow : r*r ≤ i*i + 2*r := by
    rcases le_or_gt r i with h | h
    · exact (Nat.mul_le_mul h h).trans (Nat.le_add_right _ _)
    · have h' : r = i+1 := by omega
      rw [h']
      nlinarith
  have h := Nat.mul_le_mul_right q (show k+1 ≤ K by omega)
  linarith only [hroom, hrow, hfast, hearly, h]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394409.main := by
  rintro ⟨a, root, greedy, density⟩ windows
  refine ⟨a, root, greedy, ?_⟩
  intro K hK
  obtain ⟨T, small⟩ := density (8*(K+1)*Nat.factorial K*(2*K+2))
  obtain ⟨q, hq, prime, absent, hits⟩ := windows a root greedy K
    (512*(K+1) + (8*(K+1)*Nat.factorial K*(2*K+2)+T)) hK
  have hsize : 512*(K+1) < q := by omega
  have hbig : 8*(K+1)*Nat.factorial K*(2*K+2)+T < q := by omega
  obtain ⟨r, c, hc, hr, hv⟩ := hits K hK le_rfl
  have hfast := speed root greedy small prime hsize hbig absent hc hr hv
  have hp : 0 < r := by
    by_contra! h
    have hs : r = 0 := by omega
    rw [hs] at hfast
    have hh := Nat.mul_le_mul_right q hK
    omega
  have least := greedy r c hp hc
  have good : Eligible a r c (a r c) := least.1
  have hh : K < a r c := by
    rw [hv]
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left prime.one_lt (show 0 < K by omega)
  have adj : ∀ i j, j ≤ i → Earlier r c i j → UpperOrSideNeighbor r c i j →
      1 < Nat.gcd K (a i j) := by
    intro i j hj hij hn
    have he := good.2.2 i j hj hij hn
    rw [hv] at he
    apply drop_prime prime (by omega) he
    rintro ⟨k, hk⟩
    rw [Nat.mul_comm] at hk
    have hrow : i ≤ r := by unfold Earlier at hij; omega
    obtain ⟨hk2, hkK, _⟩ :=
      speed root greedy small prime hsize hbig absent hj
        ((Nat.mul_le_mul hrow hrow).trans hr) hk
    obtain ⟨s, d, hd, hs, hsd⟩ := hits k hk2 hkK
    have eq := row_unique greedy hd hj (hsd.trans hk.symm)
    subst s
    have hKk := separate hsize hr hfast.2.2 hs
      (by unfold UpperOrSideNeighbor at hn; omega)
    exact good.2.1 i j hj hij (by rw [hk, hv, le_antisymm hkK hKk])
  obtain ⟨i, j, hj, _, he⟩ := occurs_earlier least (by omega) hh adj
  exact ⟨i, j, hj, he⟩

end OMA.R_oeis_a394409_R3
