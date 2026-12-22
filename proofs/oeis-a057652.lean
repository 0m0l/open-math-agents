import OMAStatements.S_oeis_a057652
/-!
The seven-stage lucky-sieve obstruction comes from the first proof, #86952.
A fixed set of 31 exponents covers all residues. Each obstruction repeats at
intervals of 180 exponents for as long as the difference is at least 101.
-/

namespace OMA.A057652Proof

open OMA.S_oeis_a057652

private def odds (t : ℕ) := (List.range t).map fun i => 2 * i + 1

private theorem drop_append (k i : ℕ) (a b : List ℕ) :
    dropEvery k i (a ++ b) = dropEvery k i a ++ dropEvery k (i + a.length) b := by
  induction a generalizing i with
  | nil => simp [dropEvery]
  | cons x xs ih =>
    simp only [List.cons_append, dropEvery, List.length_cons]
    rw [ih, show i + 1 + xs.length = i + (xs.length + 1) by omega]
    split <;> rfl

private theorem drop_length (k : ℕ) (a : List ℕ) :
    (dropEvery k 1 a).length = a.length - a.length / k := by
  induction a using List.reverseRecOn with
  | nil => simp [dropEvery]
  | append_singleton a x ih =>
    rw [drop_append]
    simp only [List.length_append, List.length_singleton, ih, dropEvery]
    rw [Nat.add_comm 1 a.length]
    split
    · rename_i h
      rw [Nat.succ_div_of_mod_eq_zero h]
      simp
    · rename_i h
      rw [Nat.succ_div_of_mod_ne_zero h]
      simp only [List.length_singleton]
      have := Nat.div_le_self a.length k
      omega

private theorem drop_subset (k i : ℕ) (a : List ℕ) : dropEvery k i a ⊆ a := by
  induction a generalizing i with
  | nil => simp [dropEvery]
  | cons x xs ih =>
    simp only [dropEvery]
    split
    · exact List.subset_cons_of_subset _ (ih _)
    · exact List.cons_subset_cons _ (ih _)

private theorem sieve_subset (f j : ℕ) (a : List ℕ) : luckySieve f j a ⊆ a := by
  induction f generalizing j a with
  | zero => exact fun _ h => h
  | succ f ih =>
    simp only [luckySieve]
    split
    · exact fun _ h => h
    · exact List.Subset.trans (ih ..) (drop_subset ..)

private def passes : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, r => (r % k != 0) && passes ks (r - r / k)

private def steps : List ℕ → ℕ → List ℕ → Bool
  | [], _, _ => true
  | k :: ks, j, a => (a[j]? == some k) && steps ks (j + 1) (dropEvery k 1 a)

private theorem sieve_passes (ks : List ℕ) (f j x : ℕ) (p a : List ℕ)
    (hf : ks.length ≤ f) (hp : p <+: a) (hs : steps ks j p = true)
    (hx : x ∉ a) (hl : x ∈ luckySieve f j (a ++ [x])) :
    passes ks (a.length + 1) = true := by
  induction ks generalizing f j p a with
  | nil => rfl
  | cons k ks ih =>
    cases f with
    | zero => simp at hf
    | succ f =>
      simp only [steps, Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨b, rfl⟩ := hp
      have hj : j < p.length := by
        by_contra! h
        rw [List.getElem?_eq_none h] at hs
        simp at hs
      have hk : ((p ++ b) ++ [x])[j]? = some k := by
        rw [List.append_assoc, List.getElem?_append_left hj, hs.1]
      rw [luckySieve, hk] at hl
      change x ∈ luckySieve f (j + 1) (dropEvery k 1 ((p ++ b) ++ [x])) at hl
      rw [drop_append] at hl
      have hn : x ∉ dropEvery k 1 (p ++ b) := fun h => hx (drop_subset _ _ _ h)
      have hm : (1 + (p ++ b).length) % k ≠ 0 := by
        intro h
        simp only [dropEvery, h, if_true, List.append_nil] at hl
        exact hn (sieve_subset _ _ _ hl)
      have hl' : x ∈ luckySieve f (j + 1) (dropEvery k 1 (p ++ b) ++ [x]) := by
        simpa only [dropEvery, hm, if_false] using hl
      have hp' : dropEvery k 1 p <+: dropEvery k 1 (p ++ b) :=
        ⟨_, (drop_append _ _ _ _).symm⟩
      have hr := ih f (j + 1) _ _ (by simpa using hf) hp' hs.2 hn hl'
      rw [drop_length] at hr
      simp only [passes, Bool.and_eq_true, bne_iff_ne]
      constructor
      · simpa [Nat.add_comm] using hm
      · have hd := @Nat.succ_div_of_mod_ne_zero (p ++ b).length k
          (by simpa only [Nat.add_comm 1] using hm)
        rw [hd]
        convert hr using 2
        have := Nat.div_le_self (p ++ b).length k
        omega

private theorem odds_prefix {s t : ℕ} (h : s ≤ t) : odds s <+: odds t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact List.IsPrefix.map _ ⟨_, List.range_add.symm⟩

private theorem lucky_odd {x : ℕ} (h : IsLucky x) : x % 2 = 1 := by
  have hx := sieve_subset _ _ _ h
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  omega

private def stages := [3, 7, 9, 13, 15, 21, 25]

private theorem lucky_passes {x : ℕ} {ks : List ℕ} (hx : 101 ≤ x)
    (h : IsLucky x) (hs : ks <+: stages) : passes ks ((x + 1) / 2) = true := by
  have ho := lucky_odd h
  have he : odds ((x + 1) / 2) = odds (x / 2) ++ [x] := by
    rw [show (x + 1) / 2 = x / 2 + 1 by omega]
    simp [odds, List.range_succ, show 2 * (x / 2) + 1 = x by omega]
  have hn : x ∉ odds (x / 2) := by
    intro hm
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
    simp only [List.mem_range] at hi
    omega
  have hp := odds_prefix (s := 50) (t := x / 2) (by omega)
  have hb : stages.length ≤ x := by unfold stages; simp; omega
  have hc : steps stages 1 (odds 50) = true := by decide
  change x ∈ luckySieve x 1 (odds ((x + 1) / 2)) at h
  rw [he] at h
  have hh := sieve_passes stages x 1 x _ _ hb hp hc hn h
  rw [show (odds (x / 2)).length + 1 = (x + 1) / 2 by simp [odds]; omega] at hh
  obtain ⟨rest, hr⟩ := hs
  rw [← hr] at hh
  clear hr hc hb hn hp he h ho hx
  generalize (x + 1) / 2 = r at *
  induction ks generalizing r with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.cons_append, passes, Bool.and_eq_true] at hh ⊢
    exact ⟨hh.1, ih _ hh.2⟩


-- A shift by a multiple of p preserves the divisibility tests when the
-- rank increment at each successive stage is divisible by that stage's divisor.
private def period : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, p => (k != 0) && (p % k == 0) && period ks (p - p / k)

private theorem passes_shift (ks : List ℕ) (p r q : ℕ) (h : period ks p = true) :
    passes ks (r + p * q) = passes ks r := by
  induction ks generalizing p r with
  | nil => rfl
  | cons k ks ih =>
    simp only [period, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    have he : r + p*q = r + k*(p/k*q) := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1.2)]
    have hm : (r + p * q) % k = r % k := by rw [he, Nat.add_mul_mod_self_left]
    have hd : (r + p * q) / k = r / k + p / k * q := by
      rw [he, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero h.1.1)]
    simp only [passes, hm, hd]
    rw [show r + p * q - (r / k + p / k * q) =
        (r - r / k) + (p - p / k) * q by
      rw [Nat.sub_mul]
      have h₁ := Nat.div_le_self r k
      have h₂ := Nat.mul_le_mul_right q (Nat.div_le_self p k)
      omega]
    rw [ih _ _ h.2]

private def survives (ks : List ℕ) (x : ℕ) : Bool :=
  (x % 2 == 1) && passes ks ((x + 1) / 2)

private theorem survives_mod (ks : List ℕ) (p x : ℕ) (h : period ks p = true) :
    survives ks (x % (2 * p)) = survives ks x := by
  let y := x % (2 * p)
  let z := x / (2 * p)
  have he : x = y + 2 * (p * z) := by
    rw [← Nat.mul_assoc]
    exact (Nat.mod_add_div x (2 * p)).symm
  change survives ks y = survives ks x
  rw [he]
  have hd : (y + 2 * (p * z) + 1) / 2 = (y + 1) / 2 + p * z := by
    rw [show y + 2 * (p * z) + 1 = y + 1 + 2 * (p * z) by omega]
    exact Nat.add_mul_div_left _ _ (by decide)
  simp only [survives, Nat.add_mul_mod_self_left, hd, passes_shift _ _ _ _ h]

private def E := [1,4,3,17,2,43,78,28,52,51,99,33,80,81,35,83,8,32,65,55,54,6,5,22,29,53,70,76,77,82,124]

-- Refine each residue only while all previously tested stages permit it.
private def cover (p r : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (h,t) :: ls =>
    (0 < t) && (2*t % p == 0) && (122850 % (2*t) == 0) && period (stages.take h) t &&
    (List.range (2*t/p)).all fun j =>
      let a := r + p*j
      E.any (fun e => !survives (stages.take h) ((a + 2*t - 2^e % (2*t)) % (2*t))) ||
        cover (2*t) a ls

private def obstruction (n e : ℕ) :=
  ∀ x ≥ 101, x + 2^e ≡ n [MOD 122850] → ¬ IsLucky x

private theorem sound (ls : List (ℕ × ℕ)) (n p : ℕ) (hp : 0 < p)
    (hc : cover p (n%p) ls = true) : ∃ e ∈ E, obstruction n e := by
  induction ls generalizing p with
  | nil => simp [cover] at hc
  | cons l ls ih =>
    obtain ⟨h,t⟩ := l
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨ht, hd⟩, hM⟩, hper⟩, hall⟩ := hc
    let m := 2*t
    have hd' : p ∣ m := Nat.dvd_of_mod_eq_zero hd
    have hm : 0 < m := by dsimp [m]; omega
    have hj : n%m/p < m/p := (Nat.div_lt_iff_lt_mul hp).2
      (by rw [Nat.div_mul_cancel hd']; exact Nat.mod_lt _ hm)
    have heq : n%p + p*(n%m/p) = n%m := by
      rw [← Nat.mod_mod_of_dvd n hd', Nat.mod_add_div]
    have hh := List.all_eq_true.mp hall _ (List.mem_range.mpr hj)
    rw [heq, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · obtain ⟨e,he,hh⟩ := List.any_eq_true.mp hh
      refine ⟨e,he,?_⟩
      intro x hx hxmod hl
      have hu : x ≡ n%m + m - 2^e%m [MOD m] := by
        apply Nat.ModEq.add_right_cancel (Nat.mod_modEq (2^e) m).symm
        rw [Nat.sub_add_cancel (by have := Nat.mod_lt (2^e) hm; omega)]
        exact (hxmod.of_dvd (Nat.dvd_of_mod_eq_zero hM)).trans (by simp [Nat.ModEq, m])
      change (!survives (stages.take h) ((n%m + m - 2^e%m)%m)) = true at hh
      rw [← show x % m = _ from hu, survives_mod _ _ _ hper] at hh
      simp [survives, lucky_odd hl, lucky_passes hx hl (List.take_prefix ..)] at hh
    · exact ih m hm hh

private def layers := [(1,3),(2,21),(3,63),(4,819),(5,4095),(6,12285),(7,61425)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem certificate : cover 1 0 layers = true := by decide +kernel

private theorem cycle (e j : ℕ) (he : 0 < e) : 2^(e+180*j) ≡ 2^e [MOD 122850] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  induction j with
  | zero => simp only [Nat.mul_zero,Nat.add_zero]; rfl
  | succ j ih =>
    have h : 2^181 ≡ 2 [MOD 122850] := by decide
    calc
      _ = 2^181 * 2^(k+180*j) := by rw [← pow_add]; congr 1; omega
      _ ≡ 2 * 2^(k+180*j) [MOD 122850] := h.mul_right _
      _ = 2^(k+1+180*j) := by rw [← pow_succ']; congr 1; omega
      _ ≡ _ [MOD 122850] := ih

/-- One progression of exponents is excluded for each n, with absolute period 180. -/
theorem progression (n : ℕ) : ∃ e ∈ E, 0 < e ∧ e ≤ 124 ∧ ∀ j,
    2^(e+180*j) + 101 ≤ n → ¬ IsLucky (n - 2^(e+180*j)) := by
  obtain ⟨e,he,hs⟩ := sound layers n 1 (by decide) (by simpa only [Nat.mod_one] using certificate)
  have hb : E.all (fun k => decide (0 < k ∧ k ≤ 124)) = true := by decide
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.all_eq_true.mp hb e he)
  refine ⟨e,he,h₁,h₂,?_⟩
  intro j hj
  apply hs _ (by omega)
  simpa only [Nat.sub_add_cancel (show 2^(e+180*j) ≤ n by omega)] using
    (cycle e j h₁).symm.add_left (n - 2^(e+180*j))

end OMA.A057652Proof

open OMA.S_oeis_a057652 OMA.A057652Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a057652.main := by
  apply (Set.finite_Iio (2^124+101)).subset
  intro n hn
  change n < 2^124+101
  by_contra! h
  obtain ⟨e,_,he,hle,hj⟩ := progression n
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  have hbad := hj 0 (by simpa using (show 2^e+101 ≤ n by omega))
  simp only [Nat.mul_zero, Nat.add_zero] at hbad
  exact hbad (hn e (one_lt_pow₀ (by decide) he.ne') (by omega))
