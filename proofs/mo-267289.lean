import OMAStatements.S_mo_267289
open FirstOrder Language Filter OMA.S_mo_267289
theorem OMA.solution : type_of% @OMA.S_mo_267289.main := by
  classical
  intro L V M N hM iM iN len s hs b d hb bound overhead hlim
  let B := 2 * b ^ d
  have hB : 0 < B := by dsimp [B]; positivity
  have hinj : Function.Injective (wrap (L := L) (V := V)) := by
    intro p q h
    simpa [wrap] using h
  have dis (n : ℕ) : (s n).card + (common M N (s (n+d))).card ≤ (s (n+d)).card := by
    let t := (s n).image wrap
    have ht : t ⊆ s (n+d) := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact (hs _ _).2 ((overhead p).trans (Nat.add_le_add_right ((hs _ _).1 hp) _))
    have hd : Disjoint t (common M N (s (n+d))) := by
      rw [Finset.disjoint_left]
      intro x hx hc
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      have hh := (Finset.mem_filter.mp hc).2.1 (fun _ => Classical.arbitrary M)
      exact hh (fun hf => False.elim hf)
    have hs' : common M N (s (n+d)) ⊆ s (n+d) := by intro a ha; exact (Finset.mem_filter.mp ha).1
    have hu := Finset.card_le_card (Finset.union_subset ht hs')
    rwa [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj] at hu
  have hc : (1:ℝ) - 1 / B < 1 := by
    have hp : (0:ℝ) < B := by exact_mod_cast hB
    linarith [one_div_pos.mpr hp]
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hc))
  let m := max a (len (.falsum))
  have pos (n : ℕ) (hn : m ≤ n) : 0 < (s n).card :=
    Finset.card_pos.mpr ⟨.falsum, (hs _ _).2 ((le_max_right _ _).trans hn)⟩
  have grow (n : ℕ) (hn : m ≤ n) : B * (s n).card ≤ (s (n+d)).card := by
    have h := ha (n+d) (by dsimp [m] at hn; omega)
    have hn' : m ≤ n+d := by omega
    have hpos : (0:ℝ) < (s (n+d)).card := by exact_mod_cast pos _ hn'
    have hBr : (0:ℝ) < B := by exact_mod_cast hB
    change 1 - 1 / (B:ℝ) < _ / _ at h
    rw [lt_div_iff₀ hpos] at h
    have h' := mul_lt_mul_of_pos_right h hBr
    field_simp at h'
    have hdis : ((s n).card : ℝ) + (common M N (s (n+d))).card ≤ (s (n+d)).card := by exact_mod_cast dis n
    exact_mod_cast (show (B:ℝ) * (s n).card ≤ (s (n+d)).card by nlinarith [mul_le_mul_of_nonneg_left hdis hBr.le])
  have iter (k : ℕ) : B^k ≤ (s (m+d*k)).card := by
    induction k with
    | zero => simpa using pos m le_rfl
    | succ k ih =>
      rw [pow_succ, Nat.mul_succ, ← Nat.add_assoc]
      exact (Nat.mul_le_mul_right B ih).trans (by simpa [Nat.mul_comm B] using grow (m+d*k) (by omega))
  have lim (k : ℕ) : 2^k ≤ b^(m+1) := by
    have hi := (iter k).trans (bound _)
    change (2*b^d)^k ≤ _ at hi
    rw [mul_pow, ← pow_mul, show m+d*k+1=m+1+d*k by omega, pow_add] at hi
    exact Nat.le_of_mul_le_mul_right hi (by positivity)
  have hi := lim (b^(m+1)+1)
  have hj := Nat.lt_two_pow_self (n := b^(m+1)+1)
  omega


