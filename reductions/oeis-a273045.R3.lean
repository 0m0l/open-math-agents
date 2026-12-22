import OMAStatements.S_oeis_a273045

-- Uses note #877071
-- Uses note #920723
-- A sorted integer ending in d is a sum of d decimal repunits.
-- The modular scan checks the finite initial interval here. For a larger Fibonacci
-- number, the remaining equations are separated by the number of distinct
-- repunit lengths. Erduvan and Keskin, Matematicki Vesnik 74 (2022), Theorem 3.1,
-- classify the Fibonacci numbers with at most three nonempty blocks (at least
-- three digits). The four-to-nine-block equations are the other hypothesis.

namespace OMA.R_oeis_a273045_R3

private theorem shift_powers (es : List ℕ) :
    ((es.map Nat.succ).map (fun k => 10^k : ℕ → ℕ)).sum =
      10*(es.map (fun k => 10^k)).sum := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.map_cons,List.sum_cons,ih,pow_succ',Nat.mul_add]

/-- A nonincreasing little-endian list bounded by d is a sum of d repunits;
exponents zero allow empty columns. -/
private theorem columns (ds : List ℕ) (order : ds.Pairwise (· ≥ ·)) (d : ℕ)
    (limit : ∀ x∈ds, x≤d) : ∃ es : List ℕ, es.length=d ∧
      9*Nat.ofDigits 10 ds+d=(es.map (fun e => 10^e)).sum := by
  induction ds generalizing d with
  | nil =>
    exact ⟨List.replicate d 0,by simp,by simp [Nat.ofDigits]⟩
  | cons x xs ih =>
    obtain ⟨cap,ord⟩ := List.pairwise_cons.mp order
    obtain ⟨es,len,eq⟩ := ih ord x cap
    have small := limit x (by simp)
    refine ⟨es.map Nat.succ ++ List.replicate (d-x) 0,by simp [len]; omega,?_⟩
    simp only [Nat.ofDigits_cons,List.map_append,List.sum_append]
    rw [shift_powers]
    simp
    omega

/-- With d the last actual digit all exponents are positive. -/
private theorem sparse {m : ℕ} (hm : 0 < m) (ord : (Nat.digits 10 m).reverse.Pairwise (· ≤ ·)) :
    ∃ es : List ℕ, es.length=m%10 ∧ 0<es.length ∧ es.length≤9 ∧
      (∀ e∈es, 0<e) ∧ 9*m+es.length=(es.map (fun e => 10^e)).sum := by
  have sorted : (Nat.digits 10 m).Pairwise (· ≥ ·) := List.pairwise_reverse.mp ord
  have val := Nat.ofDigits_digits 10 m
  cases hd : Nat.digits 10 m with
  | nil => rw [hd] at val; simp at val; omega
  | cons d ds =>
    rw [hd] at sorted val
    obtain ⟨cap,order⟩ := List.pairwise_cons.mp sorted
    have db := Nat.digits_lt_base (m:=m) (by decide : 1 < 10) (d:=d) (by rw [hd]; simp)
    obtain ⟨es,len,eq⟩ := columns ds order d cap
    rw [Nat.ofDigits_cons] at val
    have eq' : 9*m+d=((es.map Nat.succ).map (fun e => 10^e)).sum := by
      rw [shift_powers]; omega
    have pos : 0<d := by
      by_contra! h
      have nil : es=[] := List.length_eq_zero_iff.mp (by omega)
      simp [nil] at eq'
      omega
    refine ⟨es.map Nat.succ,by simp [len]; omega, by simpa [len] using pos,by simp [len]; omega,?_,?_⟩
    · intro e he
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
      omega
    · simpa [len] using eq'


set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem checked_small (n : ℕ) (lo : 15 ≤ n) (hi : n < 5000) :
    ¬ (Nat.digits 10 (Nat.fib n)).reverse.Pairwise (· ≤ ·) := by
  let ordered : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
      (fun _ down cap v => decide (v%10 ≤ cap) && down (v%10) (v/10))
  have read_digit (k cap v : ℕ) : ordered (k+1) cap v =
      (decide (v%10 ≤ cap) && ordered k (v%10) (v/10)) := rfl

  have of_sorted (k : ℕ) (ds : List ℕ) (cap : ℕ)
      (bound : ∀ d∈ds, d<10) (ord : ds.Pairwise (· ≥ ·)) (top : ∀ d∈ds, d≤cap) :
      ordered k cap (Nat.ofDigits 10 ds)=true := by
    induction k generalizing ds cap with
    | zero => rfl
    | succ k ih =>
      cases ds with
      | nil =>
        simpa [read_digit,Nat.ofDigits] using (ih [] 0 (by simp) (by simp) (by simp))
      | cons d ds =>
        have hd := bound d (by simp)
        have hc := top d (by simp)
        have ⟨left,right⟩ := List.pairwise_cons.mp ord
        have hv : (d+10*Nat.ofDigits 10 ds)%10=d := by omega
        have hq : (d+10*Nat.ofDigits 10 ds)/10=Nat.ofDigits 10 ds := by omega
        simp only [read_digit,Nat.ofDigits_cons,hv,hq,decide_eq_true hc,Bool.true_and]
        exact ih ds d (fun e he => bound e (by simp [he])) right left

  have sound_suffix (v k : ℕ) (sorted : (Nat.digits 10 v).reverse.Pairwise (· ≤ ·)) :
      ordered k 9 (v%10^k)=true := by
    have order := List.pairwise_reverse.mp sorted
    rw [Nat.self_mod_pow_eq_ofDigits_take k v (by decide)]
    have sub := List.take_sublist k (Nat.digits 10 v)
    have bound : ∀ d∈(Nat.digits 10 v).take k, d<10 :=
      fun d hd => Nat.digits_lt_base (by decide) (sub.subset hd)
    exact of_sorted _ _ _ bound (order.sublist sub) (fun d hd => by have := bound d hd; omega)


  let scan : ℕ → ℕ → ℕ → ℕ → Bool := fun k =>
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
      (fun _ down f g => !ordered k 9 f && down g ((f+g)%10^k))
  have scan_step (k r f g : ℕ) : scan k (r+1) f g =
      (!ordered k 9 f && scan k r g ((f+g)%10^k)) := rfl

  have scan_sound (k r start : ℕ)
      (cert : scan k r (Nat.fib start%10^k) (Nat.fib (start+1)%10^k)=true)
      (n : ℕ) (lo : start≤n) (hi : n<start+r) :
      ¬ (Nat.digits 10 (Nat.fib n)).reverse.Pairwise (· ≤ ·) := by
    induction r generalizing start with
    | zero => omega
    | succ r ih =>
      simp only [scan_step,Bool.and_eq_true,Bool.not_eq_true'] at cert
      rcases eq_or_lt_of_le lo with he | hl
      · subst n
        intro h
        rw [sound_suffix _ _ h] at cert
        simp at cert
      · apply ih (start+1) ?_ (by omega) (by omega)
        simpa only [Nat.fib_add_two,Nat.add_mod_mod,Nat.mod_add_mod] using cert.2
  apply scan_sound 24 4985 15 _ n lo hi
  dsimp only [scan,ordered]
  decide +kernel


/-- Large-index sum of repunits using at most three different positive lengths. -/
def H1 : Prop := ∀ n : ℕ, 5000 ≤ n → ∀ es : List ℕ,
    0 < es.length → es.length ≤ 9 → (∀ e ∈ es, 0 < e) → es.toFinset.card ≤ 3 →
    9 * Nat.fib n + es.length ≠ (es.map (fun e => 10^e)).sum

/-- Large-index sum of repunits using four to nine different positive lengths. -/
def H2 : Prop := ∀ n : ℕ, 5000 ≤ n → ∀ es : List ℕ,
    0 < es.length → es.length ≤ 9 → (∀ e ∈ es, 0 < e) → 4 ≤ es.toFinset.card →
    9 * Nat.fib n + es.length ≠ (es.map (fun e => 10^e)).sum

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273045.main := by
  intro few many
  constructor
  · exact ⟨⟨14, by decide⟩, by decide +kernel⟩
  · rintro m ⟨⟨n, rfl⟩, sorted⟩
    by_cases small : n ≤ 14
    · exact (Nat.fib_mono small).trans (by decide : Nat.fib 14 ≤ 377)
    by_cases finiteRange : n < 5000
    · exact (checked_small n (by omega) finiteRange sorted).elim
    have positive : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
    obtain ⟨es,_,size,cap,nonzero,eq⟩ := sparse positive sorted
    rcases Nat.lt_or_ge es.toFinset.card 4 with h | h
    · exact (few n (by omega) es size cap nonzero (by omega) eq).elim
    · exact (many n (by omega) es size cap nonzero h eq).elim

end OMA.R_oeis_a273045_R3
