import OMAStatements.S_mo_300275

open OMA.S_mo_300275
open Function

private def excess (s x : ℕ) : ℕ := x ^ s - 1

private theorem pow_sum_eq_excess_add_card (s : ℕ) (p : Multiset ℕ)
    (hp : ∀ x ∈ p, 0 < x) :
    (p.map (fun x => x ^ s)).sum = (p.map (excess s)).sum + p.card := by
  induction p using Multiset.induction_on with
  | empty => simp
  | cons x p ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have hx : 0 < x ^ s := pow_pos (hp x (by simp)) _
    rw [ih (fun y hy => hp y (by simp [hy]))]
    unfold excess
    omega

private theorem repeated (s x r : ℕ) :
    ((Multiset.replicate r x).map (excess s)).sum = r * excess s x := by
  simp [Multiset.map_replicate]

/-- Two shifted powers suffice for residues beyond the padding threshold. -/
private theorem base_padding (s r : ℕ) (hs : 1 ≤ s)
    (hr : paddingThreshold s ≤ r) :
    ∃ p : Multiset ℕ, (∀ x ∈ p, x = 2 ∨ x = 2 ^ s - 1) ∧
      p.card ≤ r ∧ (p.map (excess s)).sum = r := by
  by_cases hs₁ : s = 1
  · subst s
    refine ⟨Multiset.replicate r 2, ?_, by simp, ?_⟩
    · intro x hx
      exact Or.inl (Multiset.mem_replicate.mp hx).2
    · simp [excess]
  have hs₂ : 2 ≤ s := by omega
  let a : ℕ := 2 ^ s - 1
  let b : ℕ := a ^ s - 1
  have ha : 3 ≤ a := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hs₂
    norm_num at this
    omega
  have hsb : 0 < s := by omega
  have hab : a ≤ a ^ s := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < a) (by omega : 1 ≤ s)
  have hba : 1 ≤ b := by omega
  have hb : b + 1 = a ^ s := by omega
  let u := a - r % a
  have hu : u ≤ a := Nat.sub_le ..
  have hur : u * b ≤ r := le_trans (Nat.mul_le_mul_right b hu) hr
  have hur' : u + r = (r / a + 1) * a := by
    have hm := Nat.mod_lt r (by omega : 0 < a)
    have hdiv := Nat.mod_add_div r a
    rw [Nat.add_mul, one_mul, Nat.mul_comm (r / a)]
    omega
  have ha₁ : a ∣ u + r := ⟨r / a + 1, by simpa [Nat.mul_comm] using hur'⟩
  have ha₂ : a ∣ u * b + u := by
    rw [← Nat.mul_succ]
    change a ∣ u * (b + 1)
    rw [hb]
    exact dvd_mul_of_dvd_right (dvd_pow_self a (by omega : s ≠ 0)) u
  have hd : a ∣ r - u * b := by
    have hd' := Nat.dvd_sub ha₁ ha₂
    rwa [show u + r - (u * b + u) = r - u * b by omega] at hd'
  obtain ⟨c, hc⟩ := hd
  have hsum : c * a + u * b = r := by
    rw [Nat.mul_comm c]
    omega
  refine ⟨Multiset.replicate c 2 + Multiset.replicate u a, ?_, ?_, ?_⟩
  · intro x hx
    simpa [a, Multiset.mem_replicate] using
      (Multiset.mem_add.mp hx).imp
        (fun h => (Multiset.mem_replicate.mp h).2)
        (fun h => (Multiset.mem_replicate.mp h).2)
  · simp only [Multiset.card_add, Multiset.card_replicate]
    have h₁ := Nat.mul_le_mul_left c (show 1 ≤ a by omega)
    have h₂ := Nat.mul_le_mul_left u hba
    omega
  · simpa only [Multiset.map_add, Multiset.sum_add, repeated, excess, a, b] using hsum

/-- Greedy subtraction of shifted powers of two uses linearly many summands in the exponent bound. -/
private theorem padding (s j r : ℕ) (hs : 1 ≤ s)
    (hr₀ : paddingThreshold s ≤ r)
    (hr₁ : r < paddingThreshold s + (2 ^ s) ^ j) :
    ∃ p : Multiset ℕ,
      (∀ x ∈ p, x = 2 ^ s - 1 ∨ ∃ i : ℕ, 0 < i ∧ x = 2 ^ i) ∧
      p.card ≤ paddingThreshold s + 2 ^ s + 2 * 2 ^ s * j ∧
      (p.map (excess s)).sum = r := by
  let D : ℕ := 2 ^ s
  let T := paddingThreshold s
  have hD : 2 ≤ D := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s by omega)
    simpa [D] using h
  change T ≤ r at hr₀
  change r < T + D ^ j at hr₁
  change ∃ p : Multiset ℕ, (∀ x ∈ p, x = D - 1 ∨ ∃ i : ℕ, 0 < i ∧ x = 2 ^ i) ∧
    p.card ≤ T + D + 2 * D * j ∧ (p.map (excess s)).sum = r
  induction j generalizing r with
  | zero =>
    obtain ⟨p, hp, hc, hw⟩ := base_padding s r hs hr₀
    refine ⟨p, fun x hx => ?_, ?_, hw⟩
    rcases hp x hx with h | h
    · exact Or.inr ⟨1, by decide, by simpa using h⟩
    · exact Or.inl h
    · simp at hr₁ ⊢
      omega
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      obtain ⟨p, hp, hc, hw⟩ := base_padding s r hs hr₀
      refine ⟨p, fun x hx => ?_, ?_, hw⟩
      · rcases hp x hx with h | h
        · exact Or.inr ⟨1, by decide, by simpa using h⟩
        · exact Or.inl h
      · simp at hr₁ ⊢
        omega
    · let w := D ^ j - 1
      have hpj : 2 ≤ D ^ j := le_trans hD (by
        simpa using Nat.pow_le_pow_right (by omega : 0 < D) (show 1 ≤ j by omega))
      have hw : 0 < w := by omega
      have hww : D ^ j ≤ 2 * w := by omega
      let u := (r - T) / w
      let r' := T + (r - T) % w
      have hsize : r - T < D ^ j * D := by
        rw [pow_succ] at hr₁
        omega
      have hu : u ≤ 2 * D := by
        have hh : r - T < w * (2 * D) := by
          calc
            r - T < D ^ j * D := hsize
            _ ≤ (2 * w) * D := Nat.mul_le_mul_right _ hww
            _ = w * (2 * D) := by ring
        exact (Nat.div_lt_iff_lt_mul hw).2 (by simpa [Nat.mul_comm] using hh) |>.le
      have hparts : r' + u * w = r := by
        have hh := Nat.mod_add_div (r - T) w
        rw [Nat.mul_comm w] at hh
        dsimp [r', u]
        omega
      obtain ⟨p, hp, hc, hsum⟩ := ih r' (by dsimp [r']; omega) (by
        have := Nat.mod_lt (r - T) hw
        dsimp [r', w] at *
        omega)
      refine ⟨p + Multiset.replicate u (2 ^ j), ?_, ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_add.mp hx with hx | hx
        · exact hp x hx
        · exact Or.inr ⟨j, by omega, (Multiset.mem_replicate.mp hx).2⟩
      · simp only [Multiset.card_add, Multiset.card_replicate, Nat.mul_succ]
        omega
      · rw [Multiset.map_add, Multiset.sum_add, hsum, repeated]
        have hval : excess s (2 ^ j) = w := by
          simp only [excess, w, D, ← pow_mul, Nat.mul_comm]
        rw [hval, hparts]

private theorem sum_bound (p : Multiset ℕ) (f : ℕ → ℕ) (C : ℕ)
    (h : ∀ x ∈ p, f x ≤ C) : (p.map f).sum ≤ p.card * C := by
  induction p using Multiset.induction_on with
  | empty => simp
  | cons x p ih =>
    have hx := h x (by simp)
    have hp := ih (fun y hy => h y (by simp [hy]))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.add_mul, one_mul]
    omega

private theorem upper_count (s n k R : ℕ) (hn : n < R ^ s) :
    Finite (partitions s n k) ∧ partitionCount s n k ≤ R ^ k := by
  classical
  have hroot (p : partitions s n k) (x : ℕ) (hx : x ∈ p.val) : x < R := by
    have hmem : x ^ s ∈ p.val.map (fun y => y ^ s) :=
      Multiset.mem_map.mpr ⟨x, hx, rfl⟩
    have hsum := Multiset.le_sum_of_mem hmem
    have hsum' := p.property.2.2
    by_contra! h
    exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_left h _) (hsum' ▸ hsum))) hn
  let f (p : partitions s n k) (i : Fin k) : Fin R :=
    let l := p.val.toList
    have hlen : l.length = k := by simpa [l] using p.property.1
    let j : Fin l.length := i.cast hlen.symm
    ⟨l.get j, hroot p _ (by simpa only [l, Multiset.mem_toList] using List.get_mem (l := l) j)⟩
  have hf : Injective f := by
    intro p q hpq
    have hl : p.val.toList.length = q.val.toList.length := by
      simpa using p.property.1.trans q.property.1.symm
    have hl' : p.val.toList = q.val.toList := by
      apply List.ext_get hl
      intro j hp hq
      let i : Fin k := ⟨j, by simpa [p.property.1] using hp⟩
      exact congrArg Fin.val (congrFun hpq i)
    apply Subtype.ext
    simpa using congrArg (fun l : List ℕ => (l : Multiset ℕ)) hl'
  refine ⟨Finite.of_injective f hf, ?_⟩
  simpa [partitionCount, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hf

/-- Free odd bases encode a vector, and the other bases supply the exact sum and part count. -/
private theorem count_lower (s n k B E M R : ℕ) (hs : 1 ≤ s)
    (hE : 2 ^ s ≤ E) (heven : E % 2 = 0) (hM : 0 < M) (hk : k ≤ E)
    (hR : 4 * E * M ≤ R) (hroom : paddingThreshold s + k + k * R ^ s ≤ n)
    (j : ℕ) (hn : n < (2 ^ s) ^ j) (hBk : B ≤ k) [Finite (partitions s n k)]
    (hB : paddingThreshold s + 2 ^ s + 2 * 2 ^ s * j ≤ B) :
    M ^ (k - B) ≤ partitionCount s n k := by
  classical
  let t := k - B
  let code (f : Fin t → Fin M) (i : Fin t) : ℕ :=
    2 * ((i : ℕ) * M + (f i : ℕ)) + E + 1
  let free (f : Fin t → Fin M) : Multiset ℕ :=
    (List.ofFn (code f) : Multiset ℕ)
  have ht : t ≤ k := Nat.sub_le ..
  have code_pos (f) (i) : 0 < code f i := by simp [code]
  have code_lt (f) (i : Fin t) : code f i < R := by
    have hi : (i : ℕ) + 1 ≤ E := by have := i.isLt; omega
    have hi' := Nat.mul_le_mul_right M hi
    rw [Nat.add_mul, one_mul] at hi'
    have hfi := (f i).isLt
    have hEM : E ≤ E * M := by
      simpa using Nat.mul_le_mul_left E (show 1 ≤ M by omega)
    have hmono : 2 * (E * M) + E + 1 ≤ 4 * E * M := by
      rw [Nat.mul_assoc]
      have : 0 < E := by have := pow_pos (by decide : 0 < (2 : ℕ)) s; omega
      omega
    dsimp [code]
    omega
  have free_mem (f) (x) : x ∈ free f ↔ ∃ i, code f i = x := by
    simp [free, List.mem_ofFn]
  have free_card (f) : (free f).card = t := by simp [free]
  have free_sum (f) : ((free f).map (excess s)).sum ≤ k * R ^ s := by
    calc
      _ ≤ (free f).card * R ^ s := sum_bound _ _ _ (by
        intro x hx
        obtain ⟨i, rfl⟩ := (free_mem f x).mp hx
        exact (Nat.sub_le ..).trans (Nat.pow_le_pow_left (code_lt f i).le _))
      _ ≤ _ := by rw [free_card]; exact Nat.mul_le_mul_right _ ht
  let value (f) := ((free f).map (excess s)).sum
  let rest (f) := n - k - value f
  have hpad (f : Fin t → Fin M) :
      ∃ p : Multiset ℕ,
        (∀ x ∈ p, x = 2 ^ s - 1 ∨ ∃ i : ℕ, 0 < i ∧ x = 2 ^ i) ∧
        p.card ≤ B ∧ (p.map (excess s)).sum = rest f := by
    have hf := free_sum f
    have hr₀ : paddingThreshold s ≤ rest f := by dsimp [rest, value]; omega
    have hr₁ : rest f < paddingThreshold s + (2 ^ s) ^ j := by dsimp [rest]; omega
    obtain ⟨p, hp, hc, hw⟩ := padding s j (rest f) hs hr₀ hr₁
    exact ⟨p, hp, hc.trans hB, hw⟩
  choose fill fill_mem fill_card fill_sum using hpad
  let ones (f) := Multiset.replicate (k - (t + (fill f).card)) 1
  let total (f) := free f + fill f + ones f
  have pos (f) (x) (hx : x ∈ total f) : 0 < x := by
    rcases Multiset.mem_add.mp hx with hx | hx
    · rcases Multiset.mem_add.mp hx with hx | hx
      · obtain ⟨i, rfl⟩ := (free_mem f x).mp hx
        exact code_pos f i
      · rcases fill_mem f x hx with rfl | ⟨i, hi, rfl⟩
        · have := Nat.pow_le_pow_right (by decide : 0 < 2) hs
          norm_num at this
          omega
        · positivity
    · rw [(Multiset.mem_replicate.mp hx).2]
      decide
  have card (f) : (total f).card = k := by
    dsimp [total, ones]
    simp only [Multiset.card_add, Multiset.card_replicate, free_card]
    have := fill_card f
    dsimp [t] at *
    omega
  let pack (f : Fin t → Fin M) : partitions s n k :=
    ⟨total f, card f, pos f, by
      rw [pow_sum_eq_excess_add_card s _ (pos f), card f]
      simp only [total, Multiset.map_add, Multiset.sum_add, fill_sum, ones, repeated]
      simp [excess]
      change value f + rest f + k = n
      dsimp [rest]
      have := free_sum f
      dsimp [value] at *
      omega⟩
  have hinj : Injective pack := by
    intro f g hfg
    funext i
    have htot : total f = total g := congrArg Subtype.val hfg
    have hm : code f i ∈ total g := by
      rw [← htot]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
        (Or.inl ((free_mem f _).mpr ⟨i, rfl⟩))))
    have hcode : E < code f i := by dsimp [code]; omega
    have hodd : (code f i) % 2 = (E + 1) % 2 := by
      dsimp [code]
      omega
    have hx : code f i ∈ free g := by
      rcases Multiset.mem_add.mp hm with hm | hm
      · rcases Multiset.mem_add.mp hm with hm | hm
        · exact hm
        · rcases fill_mem g (code f i) hm with he | ⟨j, hj, he⟩
          · omega
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
            rw [pow_succ] at he
            omega
      · have he := (Multiset.mem_replicate.mp hm).2
        have he' := pow_pos (by decide : 0 < (2 : ℕ)) s
        omega
    obtain ⟨i', hi'⟩ := (free_mem g _).mp hx
    have hn' : (i' : ℕ) * M + (g i' : ℕ) = (i : ℕ) * M + (f i : ℕ) := by
      dsimp [code] at hi'
      omega
    have his : (i' : ℕ) = (i : ℕ) := by
      have hr (i : Fin t) (m : Fin M) :
          ((i : ℕ) * M + (m : ℕ)) / M = (i : ℕ) := by
        rw [Nat.mul_comm (i : ℕ), Nat.mul_add_div hM, Nat.div_eq_of_lt m.isLt, Nat.add_zero]
      simpa only [hr] using congrArg (fun x => x / M) hn'
    obtain rfl : i' = i := Fin.ext his
    exact Fin.ext (by omega)
  simpa [partitionCount, Nat.card_eq_fintype_card, t] using
    Nat.card_le_card_of_injective pack hinj

private theorem uniform_bound (s v n k : ℕ) (hs : 1 ≤ s) (hv : max s 5 ≤ v)
    (hn₀ : (2 ^ s) ^ (v ^ 2) ≤ n) (hn₁ : n < (2 ^ s) ^ ((v + 1) ^ 2))
    (hk₀ : (paddingThreshold s + 3 * 2 ^ s) * (v + 1) ^ 3 ≤ k)
    (hk₁ : k ≤ 2 ^ v) :
    0 < partitionCount s n k ∧
    |Real.log (partitionCount s n k) - (k : ℝ) / s * Real.log n| ≤
      (8 / (v : ℝ)) * ((k : ℝ) / s * Real.log n) := by
  let T := paddingThreshold s
  let D : ℕ := 2 ^ s
  let j := (v + 1) ^ 2
  let B := T + D + 2 * D * j
  let E : ℕ := 2 ^ v
  let M : ℕ := 2 ^ (v ^ 2 - 4 * v)
  let R : ℕ := 2 ^ (v ^ 2 - 2 * v)
  have hv₀ : 5 ≤ v := le_trans (le_max_right _ _) hv
  have hvs : s ≤ v := le_trans (le_max_left _ _) hv
  have hv₂ : 2 * v ≤ v ^ 2 := by nlinarith
  have hv₄ : 4 * v ≤ v ^ 2 := by nlinarith
  have hD : 0 < D := by positivity
  have hj : 1 ≤ j := by
    have h : 0 < j := by positivity
    omega
  have hE : D ≤ E := Nat.pow_le_pow_right (by decide) hvs
  have heven : E % 2 = 0 := by
    obtain ⟨u, rfl : v = u + 1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    simp [E, pow_succ]
  have hBv : B * v ≤ k := by
    have hB : B ≤ (T + 3 * D) * j := by
      calc
        B ≤ (T + D) * j + 2 * D * j := by
          have h := Nat.mul_le_mul_left (T + D) hj
          simp only [Nat.mul_one] at h
          dsimp [B]
          omega
        _ = _ := by ring
    calc
      B * v ≤ ((T + 3 * D) * j) * v := Nat.mul_le_mul_right _ hB
      _ = (T + 3 * D) * (j * v) := by ring
      _ ≤ (T + 3 * D) * (v + 1) ^ 3 := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left j (Nat.le_succ v))
      _ ≤ k := hk₀
  have hBk : B ≤ k := by
    have h := Nat.mul_le_mul_left B (show 1 ≤ v by omega)
    simpa using h.trans hBv
  have hTk : T ≤ k := (by dsimp [B]; omega : T ≤ B).trans hBk
  have hR : 4 * E * M ≤ R := by
    calc
      4 * E * M = 2 ^ (2 + v + (v ^ 2 - 4 * v)) := by
        simp only [E, M, pow_add]
        norm_num
      _ ≤ R := Nat.pow_le_pow_right (by decide) (by omega)
  have hEroom : 4 * (E * R ^ s) ≤ n := by
    calc
      4 * (E * R ^ s) = 2 ^ (2 + (v + (v ^ 2 - 2 * v) * s)) := by
        simp only [E, R, pow_add, pow_mul]
        norm_num
      _ ≤ 2 ^ (v ^ 2 * s) := by
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.sub_mul]
        have hvv := Nat.mul_le_mul_right s hv₂
        have hgap := Nat.mul_le_mul_left (2 * v) hs
        simp only [Nat.mul_one] at hgap
        omega
      _ = D ^ (v ^ 2) := by simp only [D, ← pow_mul, Nat.mul_comm s (v ^ 2)]
      _ ≤ n := hn₀
  have hroom : T + k + k * R ^ s ≤ n := by
    change k ≤ E at hk₁
    have h₁ := Nat.mul_le_mul_right (R ^ s) hk₁
    have h₂ : E ≤ E * R ^ s := by
      have hpos : 0 < R ^ s := by positivity
      have h : 1 ≤ R ^ s := by omega
      simpa using Nat.mul_le_mul_left E h
    omega
  have hnj : n < D ^ j := hn₁
  have hn' : n < (2 ^ j) ^ s := by
    simpa only [D, ← pow_mul, Nat.mul_comm s j] using hnj
  obtain ⟨hfinite, hupper⟩ := upper_count s n k (2 ^ j) hn'
  let _ : Finite (partitions s n k) := hfinite
  have hlower : M ^ (k - B) ≤ partitionCount s n k :=
    count_lower s n k B E M R hs hE heven (by positivity) hk₁ hR hroom j hnj hBk le_rfl
  have hp : 0 < partitionCount s n k :=
    lt_of_lt_of_le (by positivity : 0 < M ^ (k - B)) hlower
  refine ⟨hp, ?_⟩
  let a : ℝ := ((k - B : ℕ) : ℝ) * ((v ^ 2 - 4 * v : ℕ) : ℝ)
  let b : ℝ := (k : ℝ) * (j : ℝ)
  let L : ℝ := (k : ℝ) / s * Real.log n
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hvR : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hlogLower : a * Real.log 2 ≤ Real.log (partitionCount s n k) := by
    have hpos : (0 : ℝ) < (M : ℝ) ^ (k - B) := by positivity
    have hcast : (M : ℝ) ^ (k - B) ≤ (partitionCount s n k : ℝ) := by exact_mod_cast hlower
    have h := Real.log_le_log hpos hcast
    simpa [a, M, Real.log_pow, mul_assoc] using h
  have hlogUpper : Real.log (partitionCount s n k) ≤ b * Real.log 2 := by
    have hpos : (0 : ℝ) < (partitionCount s n k : ℝ) := by exact_mod_cast hp
    have hcast : (partitionCount s n k : ℝ) ≤ (2 ^ j : ℝ) ^ k := by exact_mod_cast hupper
    have h := Real.log_le_log hpos hcast
    simpa [b, Real.log_pow, mul_assoc] using h
  have hLn₀ : (s : ℝ) * (v : ℝ) ^ 2 * Real.log 2 ≤ Real.log n := by
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ s) ^ (v ^ 2) := by positivity
    have hcast : ((2 : ℝ) ^ s) ^ (v ^ 2) ≤ (n : ℝ) := by exact_mod_cast hn₀
    have h := Real.log_le_log hpos hcast
    simpa [Real.log_pow, mul_assoc, mul_left_comm] using h
  have hLn₁ : Real.log n ≤ (s : ℝ) * (j : ℝ) * Real.log 2 := by
    have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn₀
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hcast : (n : ℝ) ≤ (D : ℝ) ^ j := by exact_mod_cast hnj.le
    have h := Real.log_le_log hpos hcast
    simpa [D, Real.log_pow, mul_assoc, mul_left_comm] using h
  have hL₀ : (k : ℝ) * (v : ℝ) ^ 2 * Real.log 2 ≤ L := by
    calc
      _ = ((k : ℝ) / s) * ((s : ℝ) * (v : ℝ) ^ 2 * Real.log 2) := by
        field_simp
      _ ≤ L := by dsimp [L]; gcongr
  have hL₁ : L ≤ b * Real.log 2 := by
    calc
      L ≤ ((k : ℝ) / s) * ((s : ℝ) * (j : ℝ) * Real.log 2) := by dsimp [L]; gcongr
      _ = _ := by dsimp [b]; field_simp
  have hLa : a * Real.log 2 ≤ L := by
    apply le_trans _ hL₀
    dsimp [a]
    have hsub : ((v ^ 2 - 4 * v : ℕ) : ℝ) ≤ (v : ℝ) ^ 2 := by
      exact_mod_cast Nat.sub_le (v ^ 2) (4 * v)
    have hsub' : ((k - B : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k B
    gcongr
  have hgap : b - a ≤ 8 * (k : ℝ) * (v : ℝ) := by
    dsimp [b, a, j]
    push_cast [Nat.cast_sub hBk, Nat.cast_sub hv₄]
    have hBvR : (B : ℝ) * (v : ℝ) ≤ (k : ℝ) := by exact_mod_cast hBv
    have hh := mul_le_mul_of_nonneg_right hBvR hvR.le
    have hv₁R : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
    have hk₁R := mul_le_mul_of_nonneg_left hv₁R (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have hBv₀ : (0 : ℝ) ≤ (B : ℝ) * (v : ℝ) := by positivity
    nlinarith
  change |Real.log (partitionCount s n k) - L| ≤ (8 / (v : ℝ)) * L
  calc
    _ ≤ b * Real.log 2 - a * Real.log 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ (8 * (k : ℝ) * (v : ℝ)) * Real.log 2 := by rw [← sub_mul]; gcongr
    _ = (8 / (v : ℝ)) * ((k : ℝ) * (v : ℝ) ^ 2 * Real.log 2) := by
      field_simp
    _ ≤ _ := by gcongr

private theorem growing_window (s : ℕ) (hs : 1 ≤ s) :
    ∃ v₀, ∀ v ≥ v₀, max s 5 ≤ v ∧
      (∃ n : ℕ, (2 ^ s) ^ (v ^ 2) ≤ n ∧ n < (2 ^ s) ^ ((v + 1) ^ 2)) ∧
      (∃ k : ℕ, (paddingThreshold s + 3 * 2 ^ s) * (v + 1) ^ 3 ≤ k ∧ k ≤ 2 ^ v) := by
  let C : ℕ := paddingThreshold s + 3 * 2 ^ s
  have hC : 0 < (C : ℝ) := by positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 3 (show (1 : ℝ) < 2 by norm_num)
  have he : ∀ᶠ v : ℕ in Filter.atTop, (v : ℝ) ^ 3 / (2 : ℝ) ^ v < 1 / (8 * C) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨v₀, hv₀⟩ := Filter.eventually_atTop.mp he
  refine ⟨max v₀ (max s 5), fun v hv => ⟨(le_max_right _ _).trans hv, ?_, ?_⟩⟩
  · refine ⟨(2 ^ s) ^ (v ^ 2), le_rfl, ?_⟩
    have hD : 1 < (2 : ℕ) ^ s := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hs
      norm_num at h
      omega
    exact Nat.pow_lt_pow_right hD (by nlinarith)
  · refine ⟨C * (v + 1) ^ 3, le_rfl, ?_⟩
    have hv₅ : 5 ≤ v := le_trans (le_max_right _ _) ((le_max_right _ _).trans hv)
    have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
    have h := hv₀ v ((le_max_left _ _).trans hv)
    have hpow : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
    have hprod : (C : ℝ) * ((2 : ℝ) * v) ^ 3 < (2 : ℝ) ^ v := by
      have hh := (div_lt_div_iff₀ hpow (by positivity : (0 : ℝ) < 8 * C)).mp h
      nlinarith
    have hfinal : (C : ℝ) * ((v : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ v := by
      apply le_trans _ hprod.le
      have hvv : (v : ℝ) + 1 ≤ 2 * (v : ℝ) := by linarith
      gcongr
    exact_mod_cast hfinal

theorem OMA.solution : type_of% @OMA.S_mo_300275.main := by
  intro s hs
  exact ⟨growing_window s hs, fun v n k => uniform_bound s v n k hs⟩
