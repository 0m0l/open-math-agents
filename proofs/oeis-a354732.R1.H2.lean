import OMAReductions.R_oeis_a354732_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a354732_R1.H2 := by
  have hsum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
    intro l
    induction l with
    | nil => intro x hx; simp at hx
    | cons y t ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with h | h
      · omega
      · have := ih x h
        omega
  have hbp : ∀ m x y z : ℕ, OMA.S_oeis_a354732.badPairs [m, x, y, z] =
      (if 1 < Nat.gcd m x then 1 else 0) + (if 1 < Nat.gcd m y then 1 else 0) +
      (if 1 < Nat.gcd m z then 1 else 0) + (if 1 < Nat.gcd x y then 1 else 0) +
      (if 1 < Nat.gcd x z then 1 else 0) + (if 1 < Nat.gcd y z then 1 else 0) := by
    intro m x y z
    unfold OMA.S_oeis_a354732.badPairs
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp <;> first | omega | ring | (split_ifs <;> omega)
  have hQ : ∀ B : ℕ, ∃ Q : ℕ, Q.Prime ∧ B < Q := by
    intro B
    obtain ⟨Q, hQ1, hQ2⟩ := Nat.exists_infinite_primes (B + 1)
    exact ⟨Q, hQ2, by omega⟩
  have hcopQ : ∀ Q v : ℕ, Q.Prime → 0 < v → v < Q → Nat.gcd Q v = 1 := by
    intro Q v hQp hv hvQ
    exact (Nat.Prime.coprime_iff_not_dvd hQp).2 (fun h => by
      have := Nat.le_of_dvd hv h
      omega)
  have hgen : ∀ u v w B : ℕ, 2 ≤ u → 0 < v → 0 < w → Nat.gcd u v = 1 → Nat.gcd u w = 1 →
      ∃ m : ℕ, B < m ∧ 1 < Nat.gcd m u ∧ Nat.gcd m v = 1 ∧ Nat.gcd m w = 1 := by
    intro u v w B hu hv hw huv huw
    have hp : (Nat.minFac u).Prime := Nat.minFac_prime (by omega)
    have hp2 := hp.two_le
    have hpu : Nat.minFac u ∣ u := Nat.minFac_dvd u
    obtain ⟨Q, hQp, hQB⟩ := hQ (B + u + v + w)
    refine ⟨Nat.minFac u * Q, ?_, ?_, ?_, ?_⟩
    · have h1 : 2 * Q ≤ Nat.minFac u * Q := Nat.mul_le_mul_right _ hp2
      revert h1
      generalize Nat.minFac u * Q = P
      intro h1
      omega
    · have hd : Nat.minFac u ∣ Nat.gcd (Nat.minFac u * Q) u := Nat.dvd_gcd (dvd_mul_right _ _) hpu
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hd
      omega
    · have h1 : Nat.Coprime (Nat.minFac u) v := Nat.Coprime.coprime_dvd_left hpu huv
      have h2 : Nat.Coprime Q v := hcopQ Q v hQp hv (by omega)
      first
        | exact Nat.Coprime.mul_left h1 h2
        | exact Nat.Coprime.mul h1 h2
    · have h1 : Nat.Coprime (Nat.minFac u) w := Nat.Coprime.coprime_dvd_left hpu huw
      have h2 : Nat.Coprime Q w := hcopQ Q w hQp hw (by omega)
      first
        | exact Nat.Coprime.mul_left h1 h2
        | exact Nat.Coprime.mul h1 h2
  have hne : ∀ l : List ℕ, (∀ v ∈ l, 0 < v) → l.Nodup →
      (3 ≤ l.length → (if 1 < Nat.gcd (l.getD 0 0) (l.getD 1 0) then 1 else 0) +
        (if 1 < Nat.gcd (l.getD 0 0) (l.getD 2 0) then 1 else 0) +
        (if 1 < Nat.gcd (l.getD 1 0) (l.getD 2 0) then 1 else 0) ≤ 1) →
      ({m : ℕ | 0 < m ∧ m ∉ l ∧ (3 ≤ l.length →
        OMA.S_oeis_a354732.badPairs (m :: l.take 3) = 1)} : Set ℕ).Nonempty := by
    intro l hpos hnd htri
    have hnot : ∀ m : ℕ, l.sum < m → m ∉ l := by
      intro m hm hml
      have := hsum l m hml
      omega
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
    · exact ⟨1, by omega, by simp, fun h => by simp at h⟩
    · exact ⟨[x].sum + 1, by omega, hnot _ (by omega), fun h => by simp at h⟩
    · exact ⟨[x, y].sum + 1, by omega, hnot _ (by omega), fun h => by simp at h⟩
    · have hl3 : 3 ≤ (x :: y :: z :: r).length := by simp
      have ht : (if 1 < Nat.gcd x y then 1 else 0) + (if 1 < Nat.gcd x z then 1 else 0) +
          (if 1 < Nat.gcd y z then 1 else 0) ≤ 1 := htri hl3
      have hx : 0 < x := hpos x (by simp)
      have hy : 0 < y := hpos y (by simp)
      have hz : 0 < z := hpos z (by simp)
      have hxs := hsum (x :: y :: z :: r) x (by simp)
      have hys := hsum (x :: y :: z :: r) y (by simp)
      have hzs := hsum (x :: y :: z :: r) z (by simp)
      have hn1 := List.nodup_cons.mp hnd
      have hn2 := List.nodup_cons.mp hn1.2
      have hxy : x ≠ y := by
        intro h
        apply hn1.1
        rw [h]
        simp
      have hgoal : ∀ m : ℕ, (x :: y :: z :: r).sum < m →
          OMA.S_oeis_a354732.badPairs [m, x, y, z] = 1 →
          ({m : ℕ | 0 < m ∧ m ∉ (x :: y :: z :: r) ∧ (3 ≤ (x :: y :: z :: r).length →
            OMA.S_oeis_a354732.badPairs (m :: (x :: y :: z :: r).take 3) = 1)} : Set ℕ).Nonempty := by
        intro m hm hb
        refine ⟨m, ?_⟩
        show 0 < m ∧ m ∉ (x :: y :: z :: r) ∧ (3 ≤ (x :: y :: z :: r).length →
            OMA.S_oeis_a354732.badPairs (m :: (x :: y :: z :: r).take 3) = 1)
        exact ⟨by omega, hnot m hm, fun _ => hb⟩
      have h11 : ¬ (1 < 1) := by omega
      by_cases hb : (if 1 < Nat.gcd x y then 1 else 0) + (if 1 < Nat.gcd x z then 1 else 0) +
          (if 1 < Nat.gcd y z then 1 else 0) = 1
      · obtain ⟨Q, hQp, hQB⟩ := hQ (x :: y :: z :: r).sum
        apply hgoal Q hQB
        rw [hbp, hcopQ Q x hQp hx (by omega), hcopQ Q y hQp hy (by omega),
          hcopQ Q z hQp hz (by omega), if_neg h11]
        omega
      · have hb0 : (if 1 < Nat.gcd x y then 1 else 0) + (if 1 < Nat.gcd x z then 1 else 0) +
            (if 1 < Nat.gcd y z then 1 else 0) = 0 := by omega
        have c1 : Nat.gcd x y = 1 := by
          have := Nat.gcd_pos_of_pos_left y hx
          by_contra hc
          rw [if_pos (show 1 < Nat.gcd x y by omega)] at hb0
          omega
        have c2 : Nat.gcd x z = 1 := by
          have := Nat.gcd_pos_of_pos_left z hx
          by_contra hc
          rw [if_pos (show 1 < Nat.gcd x z by omega)] at hb0
          omega
        have c3 : Nat.gcd y z = 1 := by
          have := Nat.gcd_pos_of_pos_left z hy
          by_contra hc
          rw [if_pos (show 1 < Nat.gcd y z by omega)] at hb0
          omega
        by_cases hx2 : 2 ≤ x
        · obtain ⟨m, hmB, hm1, hm2, hm3⟩ := hgen x y z (x :: y :: z :: r).sum hx2 hy hz c1 c2
          apply hgoal m hmB
          rw [hbp, if_pos hm1, hm2, hm3, if_neg h11]
          omega
        · have hy2 : 2 ≤ y := by omega
          obtain ⟨m, hmB, hm1, hm2, hm3⟩ := hgen y x z (x :: y :: z :: r).sum hy2 hx hz
            (by rw [Nat.gcd_comm]; exact c1) c3
          apply hgoal m hmB
          rw [hbp, if_pos hm1, hm2, hm3, if_neg h11]
          omega
  have hs : ∀ k : ℕ, OMA.S_oeis_a354732.terms (k + 1) =
      OMA.S_oeis_a354732.next (OMA.S_oeis_a354732.terms k) :: OMA.S_oeis_a354732.terms k :=
    fun k => rfl
  have hlen : ∀ k : ℕ, (OMA.S_oeis_a354732.terms k).length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hs, List.length_cons, ih]
  have hnextval : ∀ (l : List ℕ) (v : ℕ),
      v ∈ ({m : ℕ | 0 < m ∧ m ∉ l ∧ (3 ≤ l.length →
        OMA.S_oeis_a354732.badPairs (m :: l.take 3) = 1)} : Set ℕ) →
      (∀ w : ℕ, w < v → w ∉ ({m : ℕ | 0 < m ∧ m ∉ l ∧ (3 ≤ l.length →
        OMA.S_oeis_a354732.badPairs (m :: l.take 3) = 1)} : Set ℕ)) →
      OMA.S_oeis_a354732.next l = v := by
    intro l v hv hlt
    unfold OMA.S_oeis_a354732.next
    apply le_antisymm (Nat.sInf_le hv)
    apply le_csInf ⟨v, hv⟩
    intro w hw
    by_contra h
    exact hlt w (by omega) hw
  have hv1 : OMA.S_oeis_a354732.next [] = 1 := by
    apply hnextval
    · exact ⟨by omega, by simp, fun h => by simp at h⟩
    · intro w hw hmem
      obtain ⟨h0, -, -⟩ := hmem
      omega
  have hv2 : OMA.S_oeis_a354732.next [1] = 2 := by
    apply hnextval
    · exact ⟨by omega, by simp, fun h => by simp at h⟩
    · intro w hw hmem
      obtain ⟨h0, h1, -⟩ := hmem
      interval_cases w <;> first | omega | simp at h1 | simp at h0
  have hv3 : OMA.S_oeis_a354732.next [2, 1] = 3 := by
    apply hnextval
    · exact ⟨by omega, by simp, fun h => by simp at h⟩
    · intro w hw hmem
      obtain ⟨h0, h1, -⟩ := hmem
      interval_cases w <;> first | omega | simp at h1 | simp at h0
  have ht3 : OMA.S_oeis_a354732.terms 3 = [3, 2, 1] := by
    show OMA.S_oeis_a354732.next (OMA.S_oeis_a354732.next (OMA.S_oeis_a354732.next [] :: []) ::
      OMA.S_oeis_a354732.next [] :: []) :: OMA.S_oeis_a354732.next (OMA.S_oeis_a354732.next [] :: []) ::
      OMA.S_oeis_a354732.next [] :: [] = [3, 2, 1]
    rw [hv1, hv2, hv3]
  have hinv : ∀ k : ℕ, (∀ v ∈ OMA.S_oeis_a354732.terms k, 0 < v) ∧ (OMA.S_oeis_a354732.terms k).Nodup ∧
      (3 ≤ (OMA.S_oeis_a354732.terms k).length →
        (if 1 < Nat.gcd ((OMA.S_oeis_a354732.terms k).getD 0 0) ((OMA.S_oeis_a354732.terms k).getD 1 0) then 1 else 0) +
        (if 1 < Nat.gcd ((OMA.S_oeis_a354732.terms k).getD 0 0) ((OMA.S_oeis_a354732.terms k).getD 2 0) then 1 else 0) +
        (if 1 < Nat.gcd ((OMA.S_oeis_a354732.terms k).getD 1 0) ((OMA.S_oeis_a354732.terms k).getD 2 0) then 1 else 0) ≤ 1) := by
    intro k
    induction k with
    | zero =>
      have h0 : OMA.S_oeis_a354732.terms 0 = [] := rfl
      rw [h0]
      exact ⟨by simp, List.nodup_nil, fun h => by simp at h⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨hm1, hm2, hm3⟩ := Nat.sInf_mem (hne _ h1 h2 h3)
      have hm1' : 0 < OMA.S_oeis_a354732.next (OMA.S_oeis_a354732.terms k) := hm1
      have hm2' : OMA.S_oeis_a354732.next (OMA.S_oeis_a354732.terms k) ∉
          OMA.S_oeis_a354732.terms k := hm2
      have hm3' : 3 ≤ (OMA.S_oeis_a354732.terms k).length →
          OMA.S_oeis_a354732.badPairs (OMA.S_oeis_a354732.next (OMA.S_oeis_a354732.terms k) ::
            (OMA.S_oeis_a354732.terms k).take 3) = 1 := hm3
      refine ⟨?_, ?_, ?_⟩
      · rw [hs]
        intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]
          exact hm1'
        · exact h1 x hx
      · rw [hs]
        exact List.nodup_cons.mpr ⟨hm2', h2⟩
      · intro hk
        rw [hlen] at hk
        have hk3 : k = 2 ∨ 3 ≤ k := by omega
        rcases hk3 with hk3 | hk3
        · subst hk3
          have ht3' : OMA.S_oeis_a354732.terms (2 + 1) = [3, 2, 1] := ht3
          rw [ht3']
          first
            | norm_num
            | simp
            | decide
        · have hl := hlen k
          revert hm3' hl
          rw [hs]
          generalize OMA.S_oeis_a354732.terms k = l
          generalize OMA.S_oeis_a354732.next l = m
          intro hm3' hl
          rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
          · simp only [List.length_cons, List.length_nil] at hl
            omega
          · simp only [List.length_cons, List.length_nil] at hl
            omega
          · simp only [List.length_cons, List.length_nil] at hl
            omega
          · have hb : OMA.S_oeis_a354732.badPairs [m, x, y, z] = 1 := hm3' (by simp)
            rw [hbp] at hb
            show (if 1 < Nat.gcd m x then 1 else 0) + (if 1 < Nat.gcd m y then 1 else 0) +
              (if 1 < Nat.gcd x y then 1 else 0) ≤ 1
            omega
  have hfr : ∀ k : ℕ, OMA.S_oeis_a354732.next (OMA.S_oeis_a354732.terms k) ∉
      OMA.S_oeis_a354732.terms k := by
    intro k
    obtain ⟨-, hm2, -⟩ := Nat.sInf_mem (hne _ (hinv k).1 (hinv k).2.1 (hinv k).2.2)
    exact hm2
  have hmem : ∀ k i : ℕ, 1 ≤ i → i ≤ k → OMA.S_oeis_a354732.a i ∈ OMA.S_oeis_a354732.terms k := by
    intro k
    induction k with
    | zero => intro i h1 h2; omega
    | succ k ih =>
      intro i h1 h2
      rw [hs]
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact List.mem_cons_of_mem _ (ih i h1 (by omega))
      · have hik : i = k + 1 := by omega
        subst hik
        show (OMA.S_oeis_a354732.terms (k + 1)).headD 0 ∈ _
        rw [hs]
        exact List.mem_cons.mpr (Or.inl rfl)
  have hlt : ∀ i j : ℕ, 1 ≤ i → i < j → OMA.S_oeis_a354732.a i ≠ OMA.S_oeis_a354732.a j := by
    intro i j hi hij heq
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have h1 := hmem m i hi (by omega)
    rw [heq] at h1
    exact hfr m h1
  intro i hi j hj hij
  have hi' : 1 ≤ i := hi
  have hj' : 1 ≤ j := hj
  by_contra hne'
  rcases Nat.lt_or_gt_of_ne hne' with h | h
  · exact hlt i j hi' h hij
  · exact hlt j i hj' h hij.symm
