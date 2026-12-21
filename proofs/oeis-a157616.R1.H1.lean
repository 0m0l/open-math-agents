-- Credit: @longvvy
import OMAReductions.R_oeis_a157616_R1

namespace OMA.Proof_oeis_a157616_R1_H1

open OMA.S_oeis_a157616 OMA.R_oeis_a157616_R1

/-- An alternating self-avoiding path from `(0, 0)` on the `n × n` board whose even-indexed
steps are horizontal and odd-indexed steps are vertical. -/
private def HFirstPath (n m : ℕ) : Prop :=
  ∃ p : ℕ → Cell,
    p 0 = (0, 0) ∧
    (∀ i < m, (p i).1 < n ∧ (p i).2 < n) ∧
    (∀ i < m, ∀ j < m, p i = p j → i = j) ∧
    (∀ i, i + 1 < m →
      if i % 2 = 0 then HStep (p i) (p (i + 1)) else VStep (p i) (p (i + 1)))

private lemma coversFromCorner_of_hFirstPath {n m : ℕ} (h : HFirstPath n m) :
    CoversFromCorner n m := by
  rcases h with ⟨p, h0, hbd, hinj, hstep⟩
  refine ⟨p, h0, hbd, hinj, ?_, ?_⟩
  · intro i hi
    have hs := hstep i hi
    by_cases he : i % 2 = 0
    · rw [if_pos he] at hs; exact Or.inr hs
    · rw [if_neg he] at hs; exact Or.inl hs
  · intro i hi
    have hs1 := hstep i (by omega)
    have hs2 := hstep (i + 1) hi
    by_cases he : i % 2 = 0
    · have ho : (i + 1) % 2 ≠ 0 := by omega
      rw [if_pos he] at hs1
      rw [if_neg ho] at hs2
      exact Or.inr ⟨hs1, hs2⟩
    · have he2 : (i + 1) % 2 = 0 := by omega
      rw [if_neg he] at hs1
      rw [if_pos he2] at hs2
      exact Or.inl ⟨hs1, hs2⟩

private lemma hFirstPath_one : HFirstPath 1 1 := by
  refine ⟨fun _ => (0, 0), rfl, ?_, ?_, ?_⟩
  · intro i hi; simp
  · intro i hi j hj _; omega
  · intro i hi; omega

private lemma hFirstPath_two : HFirstPath 2 4 := by
  let p : ℕ → Cell := fun i =>
    match i with
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (1, 1)
    | _ => (1, 0)
  refine ⟨p, rfl, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [p]
  · intro i hi j hj hij
    interval_cases i <;> interval_cases j <;> simp [p] at hij ⊢
  · intro i hi
    have hi' : i < 3 := by omega
    interval_cases i <;> simp [p, HStep, VStep, Step]

private lemma hFirstPath_three : HFirstPath 3 6 := by
  let p : ℕ → Cell := fun i =>
    match i with
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (1, 1)
    | 3 => (1, 0)
    | 4 => (2, 0)
    | _ => (2, 1)
  refine ⟨p, rfl, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [p]
  · intro i hi j hj hij
    interval_cases i <;> interval_cases j <;> simp [p] at hij ⊢
  · intro i hi
    have hi' : i < 5 := by omega
    interval_cases i <;> simp [p, HStep, VStep, Step]

/-- General frame-concatenation lemma: prepend an even-length border path `b` of length `L ≥ 2`
lying in `{c < 2 ∨ n - 2 ≤ r}` and ending at `(n - 2, n - 1)` to a 180°-rotated copy of an
`HFirstPath (n - 2) m` inside `{r ≤ n - 3 ∧ 2 ≤ c}`. -/
private lemma hFirstPath_concat {n L m : ℕ} (hn : 4 ≤ n) (hL2 : 2 ≤ L) (hLeven : L % 2 = 0)
    (b : ℕ → Cell)
    (hb0 : b 0 = (0, 0))
    (hbbd : ∀ i < L, (b i).1 < n ∧ (b i).2 < n)
    (hbzone : ∀ i < L, (b i).2 < 2 ∨ n - 2 ≤ (b i).1)
    (hbinj : ∀ i < L, ∀ j < L, b i = b j → i = j)
    (hbstep : ∀ i, i + 1 < L →
      if i % 2 = 0 then HStep (b i) (b (i + 1)) else VStep (b i) (b (i + 1)))
    (hblast : b (L - 1) = (n - 2, n - 1))
    (hinner : HFirstPath (n - 2) m) :
    HFirstPath n (L + m) := by
  rcases hinner with ⟨q, hq0, hqbd, hqinj, hqstep⟩
  let ref : Cell → Cell := fun x => (n - 3 - x.1, n - 1 - x.2)
  let p : ℕ → Cell := fun i => if i < L then b i else ref (q (i - L))
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp [p, show 0 < L by omega, hb0]
  · intro i hi
    by_cases hlt : i < L
    · simp only [p, if_pos hlt]; exact hbbd i hlt
    · simp only [p, if_neg hlt, ref]
      have hq' := hqbd (i - L) (by omega)
      omega
  · intro i hi j hj hij
    by_cases hiL : i < L <;> by_cases hjL : j < L
    · simp only [p, if_pos hiL, if_pos hjL] at hij
      exact hbinj i hiL j hjL hij
    · simp only [p, if_pos hiL, if_neg hjL, ref] at hij
      have hq' := hqbd (j - L) (by omega)
      have hz := hbzone i hiL
      have h1 : (b i).1 = n - 3 - (q (j - L)).1 := congrArg Prod.fst hij
      have h2 : (b i).2 = n - 1 - (q (j - L)).2 := congrArg Prod.snd hij
      omega
    · simp only [p, if_neg hiL, if_pos hjL, ref] at hij
      have hq' := hqbd (i - L) (by omega)
      have hz := hbzone j hjL
      have h1 : n - 3 - (q (i - L)).1 = (b j).1 := congrArg Prod.fst hij
      have h2 : n - 1 - (q (i - L)).2 = (b j).2 := congrArg Prod.snd hij
      omega
    · simp only [p, if_neg hiL, if_neg hjL, ref] at hij
      have hqi := hqbd (i - L) (by omega)
      have hqj := hqbd (j - L) (by omega)
      have h1 : n - 3 - (q (i - L)).1 = n - 3 - (q (j - L)).1 := congrArg Prod.fst hij
      have h2 : n - 1 - (q (i - L)).2 = n - 1 - (q (j - L)).2 := congrArg Prod.snd hij
      have hqeq : q (i - L) = q (j - L) := Prod.ext (by omega) (by omega)
      have hsub := hqinj (i - L) (by omega) (j - L) (by omega) hqeq
      omega
  · intro i hi
    by_cases h1 : i + 1 < L
    · have h0 : i < L := by omega
      simp only [p, if_pos h0, if_pos h1]
      exact hbstep i h1
    · by_cases h0 : i < L
      · have hiL : i = L - 1 := by omega
        have hodd : i % 2 ≠ 0 := by omega
        rw [if_neg hodd]
        have hp1 : p i = b (L - 1) := by dsimp only [p]; rw [if_pos h0, hiL]
        have hp2 : p (i + 1) = ref (q 0) := by
          simp only [p, if_neg h1]
          rw [show i + 1 - L = 0 by omega]
        rw [hp1, hp2, hblast, hq0]
        simp only [ref, VStep, Step]
        exact ⟨Or.inr (by omega), rfl⟩
      · simp only [p, if_neg h0, if_neg h1, ref]
        have hsub : i + 1 - L = (i - L) + 1 := by omega
        rw [hsub]
        have hmod : i % 2 = (i - L) % 2 := by omega
        have hs := hqstep (i - L) (by omega)
        have hqi := hqbd (i - L) (by omega)
        have hqj := hqbd ((i - L) + 1) (by omega)
        rw [hmod]
        by_cases he : (i - L) % 2 = 0
        · rw [if_pos he] at hs ⊢
          rcases hs with ⟨hstep2, hfst⟩
          refine ⟨?_, by omega⟩
          rcases hstep2 with h | h
          · exact Or.inr (by omega)
          · exact Or.inl (by omega)
        · rw [if_neg he] at hs ⊢
          rcases hs with ⟨hstep1, hsnd⟩
          refine ⟨?_, by omega⟩
          rcases hstep1 with h | h
          · exact Or.inr (by omega)
          · exact Or.inl (by omega)

/-- Left two-column snake: visits `(r, 0), (r, 1)` in alternating directions. -/
private def leftCell (i : ℕ) : Cell :=
  (i / 2, if (i / 2) % 2 = 0 then i % 2 else 1 - i % 2)

private lemma leftCell_snd_lt_two (i : ℕ) : (leftCell i).2 < 2 := by
  unfold leftCell; split_ifs <;> omega

private lemma leftCell_inj {i j : ℕ} (h : leftCell i = leftCell j) : i = j := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  unfold leftCell at h1 h2
  dsimp only at h1 h2
  split_ifs at h2 <;> omega

private lemma leftCell_step (i : ℕ) :
    if i % 2 = 0 then HStep (leftCell i) (leftCell (i + 1))
    else VStep (leftCell i) (leftCell (i + 1)) := by
  unfold leftCell
  by_cases he : i % 2 = 0
  · rw [if_pos he]
    have hd : (i + 1) / 2 = i / 2 := by omega
    have hm : (i + 1) % 2 = 1 := by omega
    by_cases hr : (i / 2) % 2 = 0
    · simp [HStep, Step, hd, he, hm, hr]
    · simp [HStep, Step, hd, he, hm, hr]
  · rw [if_neg he]
    have hd : (i + 1) / 2 = i / 2 + 1 := by omega
    have hm : (i + 1) % 2 = 0 := by omega
    have hmi : i % 2 = 1 := by omega
    by_cases hr : (i / 2) % 2 = 0
    · have hr1 : (i / 2 + 1) % 2 ≠ 0 := by omega
      simp [VStep, Step, hd, hmi, hm, hr, hr1]
    · have hr1 : (i / 2 + 1) % 2 = 0 := by omega
      simp [VStep, Step, hd, hmi, hm, hr, hr1]

/-- Bottom two-row snake across columns `c ≥ 2`, oscillating between rows `r0` and `r1`. -/
private def botCell (r0 r1 t : ℕ) : Cell :=
  if t % 4 = 0 then (r0, 2 + 2 * (t / 4))
  else if t % 4 = 1 then (r1, 2 + 2 * (t / 4))
  else if t % 4 = 2 then (r1, 2 + 2 * (t / 4) + 1)
  else (r0, 2 + 2 * (t / 4) + 1)

private lemma botCell_snd_ge_two (r0 r1 t : ℕ) : 2 ≤ (botCell r0 r1 t).2 := by
  unfold botCell; split_ifs <;> omega

private lemma botCell_fst_mem (r0 r1 t : ℕ) :
    (botCell r0 r1 t).1 = r0 ∨ (botCell r0 r1 t).1 = r1 := by
  unfold botCell; split_ifs <;> simp

private lemma botCell_inj {r0 r1 t1 t2 : ℕ} (hr : r0 ≠ r1)
    (h : botCell r0 r1 t1 = botCell r0 r1 t2) : t1 = t2 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  unfold botCell at h1 h2
  split_ifs at h1 h2 <;> dsimp only at h1 h2 <;> omega

private lemma botCell_step {r0 r1 : ℕ} (hr : Step r0 r1) (t : ℕ) :
    if t % 2 = 0 then VStep (botCell r0 r1 t) (botCell r0 r1 (t + 1))
    else HStep (botCell r0 r1 t) (botCell r0 r1 (t + 1)) := by
  have hsym : Step r1 r0 := hr.symm
  unfold botCell
  by_cases h0 : t % 4 = 0
  · have h1 : (t + 1) % 4 = 1 := by omega
    have hd : (t + 1) / 4 = t / 4 := by omega
    rw [if_pos (by omega : t % 2 = 0), if_pos h0, if_neg (by omega), if_pos h1, hd]
    exact ⟨hr, rfl⟩
  · by_cases h1 : t % 4 = 1
    · have h2 : (t + 1) % 4 = 2 := by omega
      have hd : (t + 1) / 4 = t / 4 := by omega
      rw [if_neg (by omega : t % 2 ≠ 0), if_neg h0, if_pos h1,
        if_neg (by omega), if_neg (by omega), if_pos h2, hd]
      exact ⟨Or.inl rfl, rfl⟩
    · by_cases h2 : t % 4 = 2
      · have h3 : (t + 1) % 4 = 3 := by omega
        have hd : (t + 1) / 4 = t / 4 := by omega
        rw [if_pos (by omega : t % 2 = 0), if_neg h0, if_neg h1, if_pos h2,
          if_neg (by omega), if_neg (by omega), if_neg (by omega), hd]
        exact ⟨hsym, rfl⟩
      · have h3 : t % 4 = 3 := by omega
        have h4 : (t + 1) % 4 = 0 := by omega
        have hd : (t + 1) / 4 = t / 4 + 1 := by omega
        rw [if_neg (by omega : t % 2 ≠ 0), if_neg h0, if_neg h1, if_neg h2, if_pos h4, hd]
        exact ⟨Or.inl (by omega), rfl⟩

/-- Unified border frame of length `L = 2 * h + 2 * n - 4`:
- `0 ≤ i < 2 * h`: `leftCell i` (rows `0 .. h - 1`, cols `0, 1`, with `h` odd so it ends at `(h - 1, 1)`),
- `i = 2 * h`: `(h, 1)`,
- `2 * h + 1 ≤ i < L`: `botCell r0 r1 (i - (2 * h + 1))`. -/
private def frameCell (h r0 r1 i : ℕ) : Cell :=
  if i < 2 * h then leftCell i
  else if i = 2 * h then (h, 1)
  else botCell r0 r1 (i - (2 * h + 1))

private lemma hFirstPath_even_step {n m : ℕ} (hn : 4 ≤ n) (heven : n % 2 = 0)
    (hinner : HFirstPath (n - 2) m) :
    HFirstPath n (4 * n - 6 + m) := by
  let h := n - 1
  refine hFirstPath_concat hn (by omega) (by omega) (frameCell h (n - 1) (n - 2))
    ?_ ?_ ?_ ?_ ?_ ?_ hinner
  · simp [frameCell, leftCell, show 0 < 2 * h by omega]
  · intro i hi
    unfold frameCell
    by_cases h1 : i < 2 * h
    · rw [if_pos h1]
      exact ⟨by unfold leftCell; dsimp only; omega, by have := leftCell_snd_lt_two i; omega⟩
    · by_cases h2 : i = 2 * h
      · rw [if_neg h1, if_pos h2]; dsimp only; omega
      · rw [if_neg h1, if_neg h2]
        constructor
        · rcases botCell_fst_mem (n - 1) (n - 2) (i - (2 * h + 1)) with hr | hr <;> omega
        · unfold botCell; split_ifs <;> dsimp only <;> omega
  · intro i hi
    unfold frameCell
    by_cases h1 : i < 2 * h
    · rw [if_pos h1]; exact Or.inl (leftCell_snd_lt_two i)
    · by_cases h2 : i = 2 * h
      · rw [if_neg h1, if_pos h2]; left; omega
      · rw [if_neg h1, if_neg h2]; right
        rcases botCell_fst_mem (n - 1) (n - 2) (i - (2 * h + 1)) with hr | hr <;> omega
  · intro i hi j hj hij
    unfold frameCell at hij
    by_cases hi1 : i < 2 * h <;> by_cases hj1 : j < 2 * h
    · rw [if_pos hi1, if_pos hj1] at hij; exact leftCell_inj hij
    · by_cases hj2 : j = 2 * h
      · rw [if_pos hi1, if_neg hj1, if_pos hj2] at hij
        have hf := congrArg Prod.fst hij; unfold leftCell at hf; dsimp only at hf; omega
      · rw [if_pos hi1, if_neg hj1, if_neg hj2] at hij
        have hs := congrArg Prod.snd hij
        have hlt := leftCell_snd_lt_two i
        have hge := botCell_snd_ge_two (n - 1) (n - 2) (j - (2 * h + 1))
        omega
    · by_cases hi2 : i = 2 * h
      · rw [if_neg hi1, if_pos hi2, if_pos hj1] at hij
        have hf := congrArg Prod.fst hij; unfold leftCell at hf; dsimp only at hf; omega
      · rw [if_neg hi1, if_neg hi2, if_pos hj1] at hij
        have hs := congrArg Prod.snd hij
        have hlt := leftCell_snd_lt_two j
        have hge := botCell_snd_ge_two (n - 1) (n - 2) (i - (2 * h + 1))
        omega
    · by_cases hi2 : i = 2 * h <;> by_cases hj2 : j = 2 * h
      · omega
      · rw [if_neg hi1, if_pos hi2, if_neg hj1, if_neg hj2] at hij
        have hs := congrArg Prod.snd hij
        have hge := botCell_snd_ge_two (n - 1) (n - 2) (j - (2 * h + 1))
        dsimp only at hs; omega
      · rw [if_neg hi1, if_neg hi2, if_neg hj1, if_pos hj2] at hij
        have hs := congrArg Prod.snd hij
        have hge := botCell_snd_ge_two (n - 1) (n - 2) (i - (2 * h + 1))
        dsimp only at hs; omega
      · rw [if_neg hi1, if_neg hi2, if_neg hj1, if_neg hj2] at hij
        have hsub := botCell_inj (by omega) hij
        omega
  · intro i hi
    unfold frameCell
    by_cases h1 : i + 1 < 2 * h
    · rw [if_pos (by omega : i < 2 * h), if_pos h1]
      exact leftCell_step i
    · by_cases h0 : i < 2 * h
      · have hi_eq : i = 2 * h - 1 := by omega
        rw [if_neg (by omega : i % 2 ≠ 0), if_pos h0, if_neg h1, if_pos (by omega : i + 1 = 2 * h)]
        unfold leftCell VStep Step
        have hd : i / 2 = h - 1 := by omega
        have hm2 : (h - 1) % 2 = 0 := by omega
        have hmi : i % 2 = 1 := by omega
        simp only [hd, hm2, hmi]
        exact ⟨Or.inl (by omega), rfl⟩
      · by_cases h2 : i = 2 * h
        · rw [if_pos (by omega : i % 2 = 0), if_neg h0, if_pos h2,
            if_neg h1, if_neg (by omega : i + 1 ≠ 2 * h)]
          rw [show i + 1 - (2 * h + 1) = 0 by omega]
          simp [botCell, HStep, Step, h]
        · rw [if_neg h0, if_neg h2, if_neg h1, if_neg (by omega : i + 1 ≠ 2 * h)]
          set t := i - (2 * h + 1)
          have ht1 : i + 1 - (2 * h + 1) = t + 1 := by omega
          rw [ht1]
          have hstep := botCell_step (r0 := n - 1) (r1 := n - 2) (Or.inr (by omega)) t
          by_cases he : i % 2 = 0
          · have hto : t % 2 ≠ 0 := by omega
            rw [if_pos he]; rw [if_neg hto] at hstep; exact hstep
          · have hte : t % 2 = 0 := by omega
            rw [if_neg he]; rw [if_pos hte] at hstep; exact hstep
  · unfold frameCell
    rw [if_neg (by omega), if_neg (by omega)]
    unfold botCell
    have hm : (4 * n - 6 - 1 - (2 * h + 1)) % 4 = 2 := by omega
    rw [if_neg (by omega), if_neg (by omega), if_pos hm]
    exact Prod.ext rfl (by omega)

private lemma hFirstPath_odd_step {n m : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    (hinner : HFirstPath (n - 2) m) :
    HFirstPath n (4 * n - 8 + m) := by
  let h := n - 2
  refine hFirstPath_concat (by omega) (by omega) (by omega) (frameCell h (n - 2) (n - 1))
    ?_ ?_ ?_ ?_ ?_ ?_ hinner
  · simp [frameCell, leftCell, show 0 < 2 * h by omega]
  · intro i hi
    unfold frameCell
    by_cases h1 : i < 2 * h
    · rw [if_pos h1]
      exact ⟨by unfold leftCell; dsimp only; omega, by have := leftCell_snd_lt_two i; omega⟩
    · by_cases h2 : i = 2 * h
      · rw [if_neg h1, if_pos h2]; dsimp only; omega
      · rw [if_neg h1, if_neg h2]
        constructor
        · rcases botCell_fst_mem (n - 2) (n - 1) (i - (2 * h + 1)) with hr | hr <;> omega
        · unfold botCell; split_ifs <;> dsimp only <;> omega
  · intro i hi
    unfold frameCell
    by_cases h1 : i < 2 * h
    · rw [if_pos h1]; exact Or.inl (leftCell_snd_lt_two i)
    · by_cases h2 : i = 2 * h
      · rw [if_neg h1, if_pos h2]; left; omega
      · rw [if_neg h1, if_neg h2]; right
        rcases botCell_fst_mem (n - 2) (n - 1) (i - (2 * h + 1)) with hr | hr <;> omega
  · intro i hi j hj hij
    unfold frameCell at hij
    by_cases hi1 : i < 2 * h <;> by_cases hj1 : j < 2 * h
    · rw [if_pos hi1, if_pos hj1] at hij; exact leftCell_inj hij
    · by_cases hj2 : j = 2 * h
      · rw [if_pos hi1, if_neg hj1, if_pos hj2] at hij
        have hf := congrArg Prod.fst hij; unfold leftCell at hf; dsimp only at hf; omega
      · rw [if_pos hi1, if_neg hj1, if_neg hj2] at hij
        have hs := congrArg Prod.snd hij
        have hlt := leftCell_snd_lt_two i
        have hge := botCell_snd_ge_two (n - 2) (n - 1) (j - (2 * h + 1))
        omega
    · by_cases hi2 : i = 2 * h
      · rw [if_neg hi1, if_pos hi2, if_pos hj1] at hij
        have hf := congrArg Prod.fst hij; unfold leftCell at hf; dsimp only at hf; omega
      · rw [if_neg hi1, if_neg hi2, if_pos hj1] at hij
        have hs := congrArg Prod.snd hij
        have hlt := leftCell_snd_lt_two j
        have hge := botCell_snd_ge_two (n - 2) (n - 1) (i - (2 * h + 1))
        omega
    · by_cases hi2 : i = 2 * h <;> by_cases hj2 : j = 2 * h
      · omega
      · rw [if_neg hi1, if_pos hi2, if_neg hj1, if_neg hj2] at hij
        have hs := congrArg Prod.snd hij
        have hge := botCell_snd_ge_two (n - 2) (n - 1) (j - (2 * h + 1))
        dsimp only at hs; omega
      · rw [if_neg hi1, if_neg hi2, if_neg hj1, if_pos hj2] at hij
        have hs := congrArg Prod.snd hij
        have hge := botCell_snd_ge_two (n - 2) (n - 1) (i - (2 * h + 1))
        dsimp only at hs; omega
      · rw [if_neg hi1, if_neg hi2, if_neg hj1, if_neg hj2] at hij
        have hsub := botCell_inj (by omega) hij
        omega
  · intro i hi
    unfold frameCell
    by_cases h1 : i + 1 < 2 * h
    · rw [if_pos (by omega : i < 2 * h), if_pos h1]
      exact leftCell_step i
    · by_cases h0 : i < 2 * h
      · have hi_eq : i = 2 * h - 1 := by omega
        rw [if_neg (by omega : i % 2 ≠ 0), if_pos h0, if_neg h1, if_pos (by omega : i + 1 = 2 * h)]
        unfold leftCell VStep Step
        have hd : i / 2 = h - 1 := by omega
        have hm2 : (h - 1) % 2 = 0 := by omega
        have hmi : i % 2 = 1 := by omega
        simp only [hd, hm2, hmi]
        exact ⟨Or.inl (by omega), rfl⟩
      · by_cases h2 : i = 2 * h
        · rw [if_pos (by omega : i % 2 = 0), if_neg h0, if_pos h2,
            if_neg h1, if_neg (by omega : i + 1 ≠ 2 * h)]
          rw [show i + 1 - (2 * h + 1) = 0 by omega]
          simp [botCell, HStep, Step, h]
        · rw [if_neg h0, if_neg h2, if_neg h1, if_neg (by omega : i + 1 ≠ 2 * h)]
          set t := i - (2 * h + 1)
          have ht1 : i + 1 - (2 * h + 1) = t + 1 := by omega
          rw [ht1]
          have hstep := botCell_step (r0 := n - 2) (r1 := n - 1) (Or.inl (by omega)) t
          by_cases he : i % 2 = 0
          · have hto : t % 2 ≠ 0 := by omega
            rw [if_pos he]; rw [if_neg hto] at hstep; exact hstep
          · have hte : t % 2 = 0 := by omega
            rw [if_neg he]; rw [if_pos hte] at hstep; exact hstep
  · unfold frameCell
    rw [if_neg (by omega), if_neg (by omega)]
    unfold botCell
    have hm : (4 * n - 8 - 1 - (2 * h + 1)) % 4 = 0 := by omega
    rw [if_pos hm]
    exact Prod.ext rfl (by omega)

private lemma hFirstPath_wf : ∀ n : ℕ, 1 ≤ n → HFirstPath n (wf n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; simpa [wf] using hFirstPath_one
    by_cases h2 : n = 2
    · subst h2; simpa [wf] using hFirstPath_two
    by_cases h3 : n = 3
    · subst h3; simpa [wf] using hFirstPath_three
    have hn4 : 4 ≤ n := by omega
    by_cases heven : n % 2 = 0
    · have hprev := ih (n - 2) (by omega) (by omega)
      have hlen : 4 * n - 6 + wf (n - 2) = wf n := by
        have hd1 : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
        have hd2 : 2 ∣ (n - 2) := Nat.dvd_of_mod_eq_zero (by omega)
        simp only [wf, show n ≠ 1 by omega, show n - 2 ≠ 1 by omega, if_false, if_pos hd1, if_pos hd2]
        zify [show 6 ≤ 4 * n by omega, show n ≤ n ^ 2 by nlinarith,
          show 2 ≤ n by omega, show n - 2 ≤ (n - 2) ^ 2 by nlinarith]
        ring
      rw [← hlen]
      exact hFirstPath_even_step hn4 heven hprev
    · have hodd : n % 2 = 1 := by omega
      have hn5 : 5 ≤ n := by omega
      have hprev := ih (n - 2) (by omega) (by omega)
      have hlen : 4 * n - 8 + wf (n - 2) = wf n := by
        have hnd1 : ¬ 2 ∣ n := by omega
        have hnd2 : ¬ 2 ∣ (n - 2) := by omega
        have hm3 : 3 ≤ n - 2 := by omega
        simp only [wf, show n ≠ 1 by omega, show n - 2 ≠ 1 by omega, if_false, if_neg hnd1, if_neg hnd2]
        zify [show 8 ≤ 4 * n by omega, show 2 * n ≤ n ^ 2 by nlinarith,
          show 2 ≤ n by omega, show 2 * (n - 2) ≤ (n - 2) ^ 2 by nlinarith]
        ring
      rw [← hlen]
      exact hFirstPath_odd_step hn5 hodd hprev

end OMA.Proof_oeis_a157616_R1_H1

theorem OMA.solution : OMA.R_oeis_a157616_R1.H1 := by
  intro n hn
  exact OMA.Proof_oeis_a157616_R1_H1.coversFromCorner_of_hFirstPath
    (OMA.Proof_oeis_a157616_R1_H1.hFirstPath_wf n hn)
