import OMAReductions.R_oeis_a088643_R1_H1_R1

namespace A088643H2

open OMA.S_oeis_a088643 (next build row)
open OMA.R_oeis_a088643_R1_H1_R1 (next_eq_of_best getLast_snoc)

lemma three_spaced {n : ℕ} (hn : 3 < n) (h₀ : n.Prime) (h₁ : (n+2).Prime)
    (h₂ : (n+4).Prime) : False := by
  have f {a : ℕ} (ha : a.Prime) (hlt : 3 < a) : ¬ 3 ∣ a := by
    intro hd
    have := (Nat.dvd_prime_two_le ha (by decide : 2 ≤ 3)).mp hd
    omega
  have := f h₀ hn
  have := f h₁ (by omega)
  have := f h₂ (by omega)
  omega

lemma forcing {m c p : ℕ} (he : Even m) (hc : 2 ≤ c) (ho : Odd c)
    (hcb : c ≤ p - m - 1) (hp : p.Prime)
    (chain : ∀ j, c < j → j ≤ p-m-1 → (2*j-1).Prime) :
    p-m-1 = c+1 ∧ (2*c+1).Prime := by
  obtain ⟨u, hu⟩ := he
  obtain ⟨v, hv⟩ := ho
  obtain ⟨w, hw⟩ := hp.odd_of_ne_two (by omega)
  have h₁ := chain (c+1) (by omega) (by omega)
  rw [show 2*(c+1)-1 = 2*c+1 by omega] at h₁
  refine ⟨?_, h₁⟩
  by_contra! hne
  have h₂ := chain (c+2) (by omega) (by omega)
  have h₃ := chain (c+3) (by omega) (by omega)
  apply three_spaced (n := 2*c+1) (by omega) h₁
  · rwa [show 2*c+1+2 = 2*(c+2)-1 by omega]
  · rwa [show 2*c+1+4 = 2*(c+3)-1 by omega]

/-- Peel pairs of reflections across P=c+a and Q=P-2k. The prefix contains
exactly the two indicated arithmetic progressions, including their order
through the current high endpoint as recorded by the build identity. -/
lemma reflection_prefix {c a k N : ℕ} (hk : 0 < k) (ha : 0 < a)
    (hp : (c+a).Prime) (hq : (c+a-2*k).Prime)
    (top : ∀ z, c+a < z → z < 2*c → ¬ z.Prime)
    (gap : ∀ z, c+a-2*k < z → z < c+a → ¬ z.Prime)
    (lowRoom : ∀ j < N, a+2*(j*k) < c) (highRoom : 2*(N*k) < c) :
    ∃ r : List ℕ, r.getLast! = c-2*(N*k) ∧
      (∀ x, x ∈ r ↔ (∃ j ≤ N, x = c-2*(j*k)) ∨ (∃ j < N, x = a+2*(j*k))) ∧
      ∀ f, build c (2*N+f) [c] = build c f r := by
  induction N with
  | zero =>
    exact ⟨[c], by simp, by simp, by simp⟩
  | succ i ih =>
    simp only [Nat.succ_mul i k] at highRoom ⊢
    have imono {j : ℕ} (hj : j ≤ i) := Nat.mul_le_mul_right k hj
    have ilt {j : ℕ} (hj : j < i) := Nat.mul_lt_mul_of_pos_right hj hk
    have hLow := lowRoom i (by omega)
    obtain ⟨r, hr, mem, rep⟩ := ih (fun j hj => lowRoom j (by omega)) (by omega)
    let l := a+2*(i*k)
    let h := c-2*(i*k+k)
    have hOdd := hp.odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := hOdd
    have first : next c r = some l := by
      apply next_eq_of_best (y := l) (by dsimp [l]; omega) hLow
      · rw [mem]
        rintro (⟨j,hj,hx⟩ | ⟨j,hj,hx⟩)
        · have := imono hj
          dsimp [l] at hx
          omega
        · have := ilt hj
          dsimp [l] at hx
          omega
      · rwa [hr, show l+(c-2*(i*k)) = c+a by dsimp [l]; omega]
      · intro z hz hzc _
        rw [hr]
        apply top <;> dsimp [l] at hz <;> omega
    have second : next c (r ++ [l]) = some h := by
      apply next_eq_of_best (by dsimp [h]; omega) (by dsimp [h]; omega)
      · simp only [List.mem_append, List.mem_singleton, mem]
        rintro ((⟨j,hj,hx⟩ | ⟨j,hj,hx⟩) | heq)
        · have := imono hj
          dsimp [h] at hx
          omega
        · dsimp [h] at hx
          omega
        · dsimp [l,h] at heq
          omega
      · rwa [getLast_snoc, show h+l = c+a-2*k by dsimp [h,l]; omega]
      · intro z hz hzc hzu hzprime
        rw [getLast_snoc] at hzprime
        have hlt : z+l < 2*c := by dsimp [l]; omega
        have hle : z+l ≤ c+a := by
          by_contra! hgt
          exact top _ hgt hlt hzprime
        have hne : z+l ≠ c+a := by
          intro heq
          apply hzu
          exact List.mem_append_left _ ((mem z).mpr (Or.inl ⟨i, le_rfl, by dsimp [l] at heq; omega⟩))
        exact gap _ (by dsimp [h] at hz; dsimp [l]; omega) (by omega) hzprime
    refine ⟨(r ++ [l]) ++ [h], getLast_snoc _ _, ?_, ?_⟩
    · intro x
      simp only [List.mem_append, List.mem_singleton, mem]
      constructor
      · rintro (((⟨j,hj,hx⟩ | ⟨j,hj,hx⟩) | hx) | hx)
        · exact Or.inl ⟨j, by omega, hx⟩
        · exact Or.inr ⟨j, by omega, hx⟩
        · exact Or.inr ⟨i, by omega, hx⟩
        · exact Or.inl ⟨i+1, le_rfl, by simpa [h,Nat.succ_mul] using hx⟩
      · rintro (⟨j,hj,hx⟩ | ⟨j,hj,hx⟩)
        · rcases Nat.eq_or_lt_of_le hj with hj | hj
          · subst j
            exact Or.inr (by simpa [h,Nat.succ_mul] using hx)
          · exact Or.inl (Or.inl (Or.inl ⟨j, by omega, hx⟩))
        · by_cases heq : j = i
          · subst j
            exact Or.inl (Or.inr hx)
          · exact Or.inl (Or.inl (Or.inr ⟨j, by omega, hx⟩))
    · intro f
      rw [show 2*(i+1)+f = 2*i+(f+1+1) by omega, rep]
      simp only [build, first, second]

lemma next_exists {c y : ℕ} {r : List ℕ} (hy : 0 < y) (hyc : y < c)
    (hyu : y ∉ r) (hyp : (y+r.getLast!).Prime) : ∃ z, next c r = some z := by
  have hm : y ∈ ((List.range c).reverse.filter fun x =>
      decide (1 ≤ x ∧ x ∉ r ∧ (x+r.getLast!).Prime)) :=
    List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr hyc),
      decide_eq_true ⟨hy,hyu,hyp⟩⟩
  unfold next
  generalize heq : List.filter _ _ = L at hm ⊢
  cases L with
  | nil => simp at hm
  | cons z zs => exact ⟨z,rfl⟩

/-- Every wide-gap residual has a genuine next greedy move. -/
lemma wide_exit {c a k N : ℕ} {r : List ℕ} (hc : 5 ≤ c) (ho : Odd c)
    (ha : 0 < a) (hk : 2 ≤ k) (hp : (c+a).Prime) (hhi : 2*(N*k) < c)
    (hr : r.getLast! = c-2*(N*k))
    (mem : ∀ x, x ∈ r ↔ (∃ j ≤ N, x = c-2*(j*k)) ∨ (∃ j < N, x = a+2*(j*k))) :
    ∃ z, next c r = some z := by
  let H := c-2*(N*k)
  have pos : 0 < H := by dsimp [H]; omega
  change r.getLast! = H at hr
  obtain ⟨v,hv⟩ := ho
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two (by omega)
  have mono {j : ℕ} (hj : j ≤ N) := Nat.mul_le_mul_right k hj
  by_cases hHa : a < H
  · let y := a+2*(N*k)
    apply next_exists (y := y) (by dsimp [y]; omega) (by dsimp [y,H] at *; omega)
    · rw [mem]
      rintro (⟨j,hj,hx⟩ | ⟨j,hj,hx⟩)
      · have := mono hj
        dsimp [y] at hx
        omega
      · have := Nat.mul_lt_mul_of_pos_right hj (by omega : 0 < k)
        dsimp [y] at hx
        omega
    · rwa [hr, show y+H=c+a by dsimp [y,H]; omega]
  by_cases h1 : H = 1
  · have free {y : ℕ} (hy : y=2 ∨ y=4) (skip : ∀ j < N, y ≠ a+2*(j*k)) :
        y ∉ r := by
      rw [mem]
      rintro (⟨j,hj,hx⟩ | ⟨j,hj,hx⟩)
      · have := mono hj
        omega
      · exact skip j hj hx
    by_cases ha2 : a = 2
    · apply next_exists (y := 4) (by decide) (by omega)
      · apply free (Or.inr rfl)
        intro j _ hj
        by_cases hj0 : j = 0
        · simp [hj0,ha2] at hj
        · have := Nat.mul_le_mul_right k (show 1 ≤ j by omega)
          simp only [one_mul] at this
          omega
      · rw [hr,h1]; decide
    · apply next_exists (y := 2) (by decide) (by omega)
      · exact free (Or.inl rfl) (by intro j _; omega)
      · rw [hr,h1]; decide
  obtain ⟨s,hs,hHs,hsH⟩ := Nat.exists_prime_lt_and_le_two_mul H (by omega)
  have hne : s ≠ 2*H := by
    rintro rfl
    have := hs.even_iff.mp (show Even (2*H) from ⟨H, by omega⟩)
    omega
  apply next_exists (y := s-H) (by omega) (by dsimp [H] at *; omega)
  · rw [mem]
    rintro (⟨j,hj,hx⟩ | ⟨j,hj,hx⟩)
    · have := mono hj
      dsimp [H] at *
      omega
    · omega
  · rwa [hr, Nat.sub_add_cancel hHs.le]

end A088643H2

namespace OMA.R_oeis_a088643_R1_H1_R1_H2_R1

open OMA.S_oeis_a088643 (next build row)
open A088643H2 (forcing reflection_prefix wide_exit)

lemma greatest_above {n : ℕ} (hn : 2 ≤ n) :
    n < Nat.findGreatest Nat.Prime (2*n-1) ∧ (Nat.findGreatest Nat.Prime (2*n-1)).Prime := by
  obtain ⟨q,hq,hnq,hqn⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hne : q ≠ 2*n := by
    rintro rfl
    have := hq.even_iff.mp (show Even (2*n) from ⟨n, by omega⟩)
    omega
  have hb : q ≤ 2*n-1 := by omega
  exact ⟨lt_of_lt_of_le hnq (Nat.le_findGreatest hb hq), Nat.findGreatest_spec hb hq⟩

lemma build_keeps {n : ℕ} (f : ℕ) {r : List ℕ} {x : ℕ} (hx : x ∈ r) :
    x ∈ build n f r := by
  induction f generalizing r with
  | zero => exact hx
  | succ f ih =>
    simp only [build]
    split
    · exact hx
    · exact ih (List.mem_append_left _ hx)

lemma build_bounds {n : ℕ} (f : ℕ) {r : List ℕ}
    (hr : ∀ x ∈ r, 1 ≤ x ∧ x ≤ n) : ∀ x ∈ build n f r, 1 ≤ x ∧ x ≤ n := by
  induction f generalizing r with
  | zero => exact hr
  | succ f ih =>
    simp only [build]
    split
    · exact hr
    · rename_i y hy
      apply ih
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hr x hx
      · obtain rfl := List.mem_singleton.mp hx
        unfold next at hy
        have hmem := List.mem_filter.mp (List.mem_of_head? hy)
        have hlt : x < n := List.mem_range.mp (List.mem_reverse.mp hmem.1)
        exact ⟨(of_decide_eq_true hmem.2).1, hlt.le⟩

/-- In the inner twin-prime case only the smaller replay row is needed. -/
def H1 : Prop :=
  ∀ m c : ℕ, 2 ≤ m → Even m → ¬ (2*m-1).Prime →
    Nat.findGreatest Nat.Prime (2*m-1) = m+c+2 → (m+c).Prime →
    2 ≤ c → Odd c → ¬ (2*c-1).Prime → (2*c+1).Prime →
    let P := Nat.findGreatest Nat.Prime (2*c-1)
    (P-2).Prime → 1 ≤ P-c-1 → (row (P-c-1)).toFinset = Finset.Icc 1 (P-c-1)

/-- In a wider gap, cover just the entries missing after the maximal forced
two-prime prefix. The room conditions specify its last admissible pair. -/
def H2 : Prop :=
  ∀ m c : ℕ, 2 ≤ m → Even m → ¬ (2*m-1).Prime →
    Nat.findGreatest Nat.Prime (2*m-1) = m+c+2 → (m+c).Prime →
    2 ≤ c → Odd c → ¬ (2*c-1).Prime → (2*c+1).Prime →
    let P := Nat.findGreatest Nat.Prime (2*c-1)
    let Q := Nat.findGreatest Nat.Prime (P-1)
    let k := (P-Q)/2
    let a := P-c
    2 ≤ k → ∀ N : ℕ, 1 ≤ N → 2*(N*k) < c → a+2*((N-1)*k) < c →
    (c ≤ 2*((N+1)*k) ∨ c ≤ a+2*(N*k)) →
    ∀ r : List ℕ, r.getLast! = c-2*(N*k) →
    (∀ x, x ∈ r ↔ (∃ j ≤ N, x = c-2*(j*k)) ∨ (∃ j < N, x = a+2*(j*k))) →
    ∀ y, next c r = some y →
    ∀ x, 1 ≤ x → x ≤ c → x ∉ r ++ [y] → x ∈ build c (c-2*N-1) (r ++ [y])

theorem main : H1 → H2 → OMA.R_oeis_a088643_R1_H1_R1.H2 := by
  intro twins wide m hm he hmcomp
  dsimp only
  intro hmt c hc hcb ho hccomp chain
  let p := Nat.findGreatest Nat.Prime (2*m-1)
  have hp := (greatest_above hm).2
  obtain ⟨hb,hcp⟩ := forcing he hc ho hcb hp chain
  have hw : p = m+c+2 := by change p-m-1 = c+1 at hb; omega
  have hmt' : (m+c).Prime := by
    change (p-2).Prime at hmt
    rwa [show m+c = p-2 by omega]
  let P := Nat.findGreatest Nat.Prime (2*c-1)
  obtain ⟨hcP,hP⟩ := greatest_above hc
  change c < P at hcP
  change P.Prime at hP
  have hPbound : P ≤ 2*c-1 := Nat.findGreatest_le _
  have top : ∀ z, P < z → z < 2*c → ¬z.Prime :=
    fun z hz hb' => Nat.findGreatest_is_greatest hz (by omega)
  by_cases ht : (P-2).Prime
  · apply OMA.R_oeis_a088643_R1_H1_R1.complete_of_twins hcP (by omega) hP ht top
    exact twins m c hm he hmcomp hw hmt' hc ho hccomp hcp ht
  let Q := Nat.findGreatest Nat.Prime (P-1)
  let a := P-c
  let k := (P-Q)/2
  have hco := ho
  obtain ⟨v,hv⟩ := hco
  have h3 : 3 ≤ P-1 := by omega
  have hQ3 : 3 ≤ Q := Nat.le_findGreatest h3 Nat.prime_three
  have hQ : Q.Prime := Nat.findGreatest_spec h3 Nat.prime_three
  have hQP : Q ≤ P-1 := Nat.findGreatest_le _
  obtain ⟨v₁,hv₁⟩ := hP.odd_of_ne_two (by omega)
  obtain ⟨v₂,hv₂⟩ := hQ.odd_of_ne_two (by omega)
  have hPk : P = Q+2*k := by dsimp [k]; omega
  have hk : 2 ≤ k := by
    by_contra! hsmall
    have hEq : P-2 = Q := by omega
    exact ht (hEq ▸ hQ)
  have ha : 0 < a := by dsimp [a]; omega
  have hca : c+a = P := by dsimp [a]; omega
  obtain ⟨s,hs,has,hsa⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have haQ : a < Q := lt_of_lt_of_le has (Nat.le_findGreatest (show s ≤ P-1 by omega) hs)
  have gap : ∀ z, Q < z → z < P → ¬z.Prime :=
    fun z hz hzp => Nat.findGreatest_is_greatest hz (by omega)
  let room (t : ℕ) := 2*(t*k) < c ∧ a+2*((t-1)*k) < c
  let N := Nat.findGreatest room c
  have hOne : room 1 := by simp [room]; omega
  have hN : 1 ≤ N := Nat.le_findGreatest (by omega : 1 ≤ c) hOne
  have hRoom : room N := Nat.findGreatest_spec (by omega : 1 ≤ c) hOne
  obtain ⟨hhi,hlo⟩ := hRoom
  have hNk : N ≤ N*k := by simpa using Nat.mul_le_mul_left N (show 1 ≤ k by omega)
  have last : ¬ room (N+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self N) (by omega)
  have stop : c ≤ 2*((N+1)*k) ∨ c ≤ a+2*(N*k) := by
    simp only [room, Nat.add_sub_cancel] at last
    omega
  have hL : ∀ j < N, a+2*(j*k) < c := by
    intro j hj
    have := Nat.mul_le_mul_right k (show j ≤ N-1 by omega)
    omega
  have hqEq : c+a-2*k = Q := by omega
  obtain ⟨r, hr, mem, rep⟩ := reflection_prefix (by omega : 0 < k) ha (hca ▸ hP)
    (hqEq ▸ hQ) (hca ▸ top) (by rwa [hca, show P-2*k = Q by omega]) hL hhi
  have hc5 : 5 ≤ c := by
    by_contra! hsmall
    have hc3 : c = 3 := by omega
    rw [hc3] at hccomp
    exact hccomp (by decide)
  obtain ⟨y,hy⟩ := wide_exit hc5 ho ha hk (hca ▸ hP) hhi hr mem
  have eqRow : row c = build c (c-2*N-1) (r ++ [y]) := by
    unfold row
    conv_lhs => enter [2]; rw [show c = 2*N+(c-2*N-1+1) by omega]
    rw [rep, build, hy]
  have covers := wide m c hm he hmcomp hw hmt' hc ho hccomp hcp hk N hN hhi hlo stop r hr mem y hy
  apply Finset.ext
  intro x
  simp only [List.mem_toFinset, Finset.mem_Icc]
  constructor
  · exact build_bounds c (r := [c]) (by simp; omega) x
  · rintro ⟨hx,hxc⟩
    rw [eqRow]
    by_cases hxr : x ∈ r ++ [y]
    · exact build_keeps _ hxr
    · exact covers x hx hxc hxr

end OMA.R_oeis_a088643_R1_H1_R1_H2_R1
