import OMAReductions.R_oeis_a362631_R1

/-!
The conjecture on A362631 asks for every positive integer. We first prove,
without hypotheses, that every prime p supplies the whole column
p, 2p, ..., p². A counting argument prevents the first product of p
and a larger prime from arriving while one of these entries is missing.

The observation that a gap after a multiple of the largest prime forces
another multiple is also used in the sibling prime-order proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a362631.R1.H2.lean#L182-L189 (via LTS Wiki)
-/

namespace OMA.R_oeis_a362631_R1_H1_R1

open OMA.S_oeis_a362631

lemma young (i : ℕ) (hi : i ≤ 3) : a i = i := by simp [a, hi]

lemma head_step (k : ℕ) : a (k+4) = next (terms k) := by
  simp [a, show ¬ k+4 ≤ 3 by omega, show k+4-3 = k+1 by omega, terms]

lemma history (k : ℕ) :
    (∃ l, terms k = a (k+3) :: a (k+2) :: l) ∧
    ∀ v, v ∈ terms k ↔ ∃ i, 0 < i ∧ i ≤ k+3 ∧ a i = v := by
  induction k with
  | zero =>
    constructor
    · exact ⟨[1], by rw [young 3 le_rfl, young 2 (by decide)]; rfl⟩
    · intro v
      constructor
      · simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl)
        · exact ⟨3, by decide, by decide, young 3 le_rfl⟩
        · exact ⟨2, by decide, by decide, young 2 (by decide)⟩
        · exact ⟨1, by decide, by decide, young 1 (by decide)⟩
      · rintro ⟨i, hi, hi', rfl⟩
        rw [young i hi']
        simp [terms]
        omega
  | succ k ih =>
    have recEq : terms (k+1) = a (k+4) :: terms k := by rw [head_step]; rfl
    constructor
    · obtain ⟨l, hl⟩ := ih.1
      exact ⟨a (k+2) :: l, by rw [recEq, hl]⟩
    · intro v
      rw [recEq, List.mem_cons, ih.2]
      constructor
      · rintro (rfl | ⟨i,h,t,hv⟩)
        · exact ⟨k+4, by omega, le_rfl, rfl⟩
        · exact ⟨i,h,by omega,hv⟩
      · rintro ⟨i,h,t,rfl⟩
        by_cases hi : i = k+4
        · exact Or.inl (by rw [hi])
        · exact Or.inr ⟨i,h,by omega,rfl⟩

/-- An indexed specification of a greedy turn, including the fallback d = 1. -/
lemma rule (i : ℕ) (hi : 4 ≤ i) :
    0 < a i ∧ (∀ j, 0 < j → j < i → a j ≠ a i) ∧
    ∃ d : ℕ, 0 < d ∧ (d = 1 ∨ d.Prime ∧ d ∣ a (i-2) ∧ ¬ d ∣ a (i-1)) ∧
      (∀ p : ℕ, p.Prime → a (i-2) ≠ 0 → p ∣ a (i-2) → (¬ p ∣ a (i-1)) → p ≤ d) ∧
      d ∣ a i ∧ ∀ v : ℕ, 0 < v → d ∣ v → v < a i → ∃ j, 0 < j ∧ j < i ∧ a j = v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨⟨l, hl⟩, mem⟩ := history k
  let S := (a (k+2)).primeFactors.filter (fun p => ¬ p ∣ a (k+3))
  let d := if h : S.Nonempty then S.max' h else 1
  have hspec : d = 1 ∨ d.Prime ∧ d ∣ a (k+2) ∧ ¬ d ∣ a (k+3) := by
    by_cases h : S.Nonempty
    · have hmem : d ∈ S := by simp only [d, dif_pos h]; exact Finset.max'_mem _ h
      obtain ⟨hfac, hh⟩ := Finset.mem_filter.mp hmem
      exact Or.inr ⟨(Nat.mem_primeFactors.mp hfac).1, (Nat.mem_primeFactors.mp hfac).2.1, hh⟩
    · exact Or.inl (by simp [d,h])
  have hd : 0 < d := hspec.elim (fun e => by omega) (fun r => r.1.pos)
  let U := {v : ℕ | 0 < v ∧ v ∉ terms k ∧ d ∣ v}
  have he : a (k+4) = sInf U := by
    rw [head_step]
    unfold U
    rw [hl]
    by_cases h : (a (k+2)).primeFactors.filter (fun p => ¬ p ∣ a (k+3)) |>.Nonempty <;>
      simp [next,d,S,h]
  have hne : U.Nonempty := by
    let w := (terms k).toFinset.sup id
    have hw : w < d * (w+1) := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hd)
    refine ⟨d*(w+1), by omega, ?_, dvd_mul_right _ _⟩
    intro hm
    exact hw.not_ge (Finset.le_sup (f := id) (List.mem_toFinset.mpr hm))
  have ok : a (k+4) ∈ U := he.symm ▸ Nat.sInf_mem hne
  obtain ⟨hpos, hnew, hdiv⟩ := ok
  refine ⟨hpos, fun j hj hj' hjv => hnew ((mem _).mpr ⟨j,hj,by omega,hjv⟩),
    d,hd,hspec,?_,hdiv,?_⟩
  · intro p hp hz hy hx
    have hm : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hy,hz⟩,hx⟩
    have hs : S.Nonempty := ⟨p,hm⟩
    rw [show d = S.max' hs by simp [d, hs]]
    exact Finset.le_max' _ _ hm
  · intro v hv hvd hlt
    have hv' : v ∈ terms k := by
      by_contra h
      have hc : a (k+4) ≤ v := he.trans_le (Nat.sInf_le (s := U) ⟨hv,h,hvd⟩)
      omega
    obtain ⟨j,hj,hj',hjv⟩ := (mem v).mp hv'
    exact ⟨j,hj,by omega,hjv⟩

lemma positive {j : ℕ} (hj : 0 < j) : 0 < a j := by
  by_cases h : j ≤ 3
  · rwa [young j h]
  · exact (rule j (by omega)).1

lemma distinct {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (he : a i = a j) : i = j := by
  have aux (s t : ℕ) (hs : 0 < s) (hlt : s < t) : a s ≠ a t := by
    by_cases h : t ≤ 3
    · rw [young t h, young s (by omega)]
      omega
    · exact (rule t (by omega)).2.1 s hs hlt
  rcases lt_trichotomy i j with h|h|h
  · exact (aux _ _ hi h he).elim
  · exact h
  · exact (aux _ _ hj h he.symm).elim

lemma escape (B : ℕ) : ∃ N, ∀ j : ℕ, N < j → B < a j := by
  induction B with
  | zero => exact ⟨0, fun _ hj => positive hj⟩
  | succ B ih =>
    obtain ⟨n, h⟩ := ih
    by_cases ex : ∃ i : ℕ, 0 < i ∧ a i = B+1
    · obtain ⟨i,hi,he⟩ := ex
      refine ⟨max i n, fun j hj => ?_⟩
      have := h j (by omega)
      have hn : a j ≠ B+1 := fun e => (show i ≠ j by omega)
        (distinct hi (by omega) (he.trans e.symm))
      omega
    · refine ⟨n, fun j hj => ?_⟩
      have := h j hj
      have hn : a j ≠ B+1 := fun e => ex ⟨j,by omega,e⟩
      omega

/-- Prime factors of the terms are unbounded. -/
lemma big_exists (p : ℕ) (hp : p.Prime) :
    ∃ i, 0 < i ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a i := by
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨n,hn⟩ := escape (p*q)
  obtain ⟨d,hd,hs,_,hdv,hg⟩ := (rule (n+4) (by omega)).2.2
  by_cases hc : p < d
  · exact ⟨n+4, by omega,d,hs.elim (fun e => by have := hp.two_le; omega) (fun h => h.1),hc,hdv⟩
  have hl : d*q < a (n+4) := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : d ≤ p))
    (hn _ (by omega))
  obtain ⟨i,hi,_,e⟩ := hg _ (Nat.mul_pos hd hq'.pos) (dvd_mul_right _ _) hl
  exact ⟨i,hi,q,hq',by omega,by rw [e]; exact dvd_mul_left _ _⟩

/-- An earlier small p-multiple strictly precedes the very first
term with a factor larger than p. -/
lemma anchor {p : ℕ} (hp : p.Prime) :
    ∃ b : ℕ, 2 ≤ b ∧ p ∣ a b ∧ a b < p*p ∧
      ∀ i, 0 < i → (∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a i) → b < i := by
  classical
  let P := fun i => 0 < i ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a i
  have hx : ∃ i, P i := big_exists p hp
  let j := Nat.find hx
  obtain ⟨hj,q,hq,hpq,hqj⟩ := (show P j from Nat.find_spec hx)
  have upper : p < a j := hpq.trans_le (Nat.le_of_dvd (positive hj) hqj)
  have high (s : ℕ) (s1 : 0 < s) (s2 : s < j) (r : ℕ) (hr : r.Prime) (hrd : r ∣ a s) :
      r ≤ p := le_of_not_gt (fun h => Nat.find_min hx s2 ⟨s1,r,hr,h,hrd⟩)
  have pp := hp.two_le
  have pre : ∃ b, 0 < b ∧ b < j ∧ p ∣ a b ∧ a b < p*p := by
    by_cases hj3 : j ≤ 3
    · rw [young j hj3] at upper
      refine ⟨p,hp.pos,upper,?_,?_⟩ <;> rw [young p (by omega)]
      nlinarith
    obtain ⟨d,hd,hs,_,hdv,hg⟩ := (rule j (by omega)).2.2
    have hdp : d ≤ p := hs.elim (fun e => by omega)
      (fun h => high (j-2) (by omega) (by omega) d h.1 h.2.1)
    have cop : Nat.Coprime q d := hq.coprime_iff_not_dvd.mpr
      (fun h => hpq.not_ge ((Nat.le_of_dvd hd h).trans hdp))
    have he : d*q ≤ a j := Nat.le_of_dvd (positive hj)
      (cop.symm.mul_dvd_of_dvd_of_dvd hdv hqj)
    by_cases hd' : d = p
    · obtain ⟨i,hi,hij,h⟩ := hg p hp.pos (hd' ▸ dvd_refl _) upper
      exact ⟨i,hi,hij,by rw [h],by rw [h]; nlinarith⟩
    have hl := (Nat.mul_lt_mul_of_pos_left hpq hd).trans_le he
    obtain ⟨i,hi,hij,h⟩ := hg _ (Nat.mul_pos hd hp.pos) (dvd_mul_right _ _) hl
    exact ⟨i,hi,hij,by rw [h]; exact dvd_mul_left _ _,
      by rw [h]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos⟩
  obtain ⟨b,hb,hbj,hdiv,hlt⟩ := pre
  have hb2 : 2 ≤ b := by
    by_contra! h
    rw [young b (by omega)] at hdiv
    have := Nat.le_of_dvd hb hdiv
    omega
  exact ⟨b,hb2,hdiv,hlt,fun i hi h => hbj.trans_le (Nat.find_min' hx ⟨hi,h⟩)⟩

/-- Until p first shares a term with a larger prime, it cannot be absent
for two consecutive turns following any hit. -/
lemma forceGap {p b j : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hbp : p ∣ a b)
    (hj : b < j) (hj0 : ¬ p ∣ a j)
    (clean : ∀ i : ℕ, 0 < i → i < j → p ∣ a i → ∀ q : ℕ, q.Prime → q ∣ a i → q ≤ p) :
    p ∣ a (j+1) ∧ ∀ v, 0 < v → p ∣ v → v < a (j+1) → ∃ i, 0 < i ∧ i < j+1 ∧ a i = v := by
  have jump (i : ℕ) (hi : b < i) (hle : i ≤ j) (h1 : p ∣ a (i-1)) (h2 : ¬ p ∣ a i) :
      p ∣ a (i+1) ∧ ∀ v, 0 < v → p ∣ v → v < a (i+1) → ∃ t, 0 < t ∧ t < i+1 ∧ a t = v := by
    obtain ⟨d,hd,hs,hm,hdv,hg⟩ := (rule (i+1) (by omega)).2.2
    rw [show i+1-2=i-1 by omega, Nat.add_sub_cancel] at hs hm
    have hlow := hm p hp (positive (by omega)).ne' h1 h2
    have hu : d ≤ p := hs.elim (fun h => by have := hp.two_le; omega)
      (fun h => clean (i-1) (by omega) (by omega) h1 d h.1 h.2.1)
    exact le_antisymm hu hlow ▸ And.intro hdv hg
  have pair : ∀ i, b < i → i ≤ j → p ∣ a (i-1) ∨ p ∣ a i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi hle
      rw [Nat.add_sub_cancel]
      by_cases h : b = i
      · exact Or.inl (h ▸ hbp)
      by_cases hd : p ∣ a i
      · exact Or.inl hd
      exact Or.inr (jump i (by omega) (by omega) ((ih (by omega) (by omega)).resolve_right hd) hd).1
  exact jump j hj le_rfl ((pair j hj le_rfl).resolve_right hj0) hj0

/-- Some term pairs p with a prime larger than p. Otherwise every d times
p times q, for fixed prime q > p, would remain available. Eventually the
chosen divisors would all exceed p, leaving two consecutive p-free terms. -/
lemma mixed_exists {p : ℕ} (hp : p.Prime) :
    ∃ i, 0 < i ∧ p ∣ a i ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a i := by
  by_contra missing
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨b,hb,hbp,_,_⟩ := anchor hp
  obtain ⟨n,hn⟩ := escape (p*(p*q))
  have clean (i : ℕ) (hi : 0 < i) (h : p ∣ a i) (r : ℕ) (hr : r.Prime) (hd : r ∣ a i) :
      r ≤ p := le_of_not_gt (fun hl => missing ⟨i,hi,h,r,hr,hl,hd⟩)
  have late (j : ℕ) (hj : n+4 ≤ j) : ¬ p ∣ a j := by
    intro hy
    obtain ⟨d,hd,hs,_,hdv,hg⟩ := (rule j (by omega)).2.2
    have hdp : d ≤ p := hs.elim (fun h => by have := hp.two_le; omega)
      (fun h => clean j (by omega) hy d h.1 hdv)
    have hlt := lt_of_le_of_lt (Nat.mul_le_mul_right (p*q) hdp) (hn j (by omega))
    obtain ⟨i,hi,_,hv⟩ := hg _ (Nat.mul_pos hd (Nat.mul_pos hp.pos hqp.pos)) (dvd_mul_right _ _) hlt
    have hfac : p ∣ a i ∧ q ∣ a i := by
      rw [hv]
      exact ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _, dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
    exact missing ⟨i,hi,hfac.1,q,hqp,hq,hfac.2⟩
  let j := n+4+b
  have hf := forceGap hp hb hbp (show b < j by unfold j; omega)
    (late j (by unfold j; omega)) (fun i hi _ => clean i hi)
  exact late (j+1) (by unfold j; omega) hf.1

/-- If a product contains p and a larger prime q and was selected by
a prime d different from p, isolate a p-free multiple u of d and q. -/
lemma strip {p q d z : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hd : d.Prime) (hdp : d ≠ p) (hpz : p ∣ z) (hqz : q ∣ z) (hdz : d ∣ z) :
    ∃ u : ℕ, 0 < u ∧ d ∣ u ∧ q ∣ u ∧ ¬ p ∣ u ∧ u*p ∣ z := by
  have hpq' : ¬ p ∣ q := (Nat.prime_dvd_prime_iff_eq hp hq).not.mpr hpq.ne
  have hpd' : ¬ p ∣ d := (Nat.prime_dvd_prime_iff_eq hp hd).not.mpr (Ne.symm hdp)
  suffices h : ∃ u : ℕ, 0 < u ∧ d ∣ u ∧ q ∣ u ∧ ¬ p ∣ u ∧ u ∣ z by
    obtain ⟨u,hu,hdu,hqu,hpu,huz⟩ := h
    exact ⟨u,hu,hdu,hqu,hpu,(hp.coprime_iff_not_dvd.mpr hpu).symm.mul_dvd_of_dvd_of_dvd huz hpz⟩
  by_cases eq : d = q
  · exact ⟨q,hq.pos,by rw [eq],dvd_refl _,hpq',hqz⟩
  exact ⟨d*q,Nat.mul_pos hd.pos hq.pos,dvd_mul_right _ _,dvd_mul_left _ _,
    fun h => (hp.dvd_mul.mp h).elim hpd' hpq', Nat.Prime.dvd_mul_of_dvd_ne eq hd hq hdz hqz⟩

/-- There are only p-1 positive multiples of p below p². -/
lemma noRoom {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ)
    (good : ∀ k, k < p → 0 < f k ∧ p ∣ f k ∧ f k < p*p)
    (inj : ∀ i j, i < p → j < p → f i = f j → i = j) : False := by
  let g := fun k => f k / p - 1
  have bound (k : ℕ) (hk : k < p) : 0 < f k / p ∧ f k / p < p := by
    obtain ⟨hpos,hd,hlt⟩ := good k hk
    exact ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) hp.pos, (Nat.div_lt_iff_lt_mul hp.pos).mpr hlt⟩
  have hcard : (Finset.range (p-1)).card < (Finset.range p).card := by
    simp only [Finset.card_range]
    have := hp.two_le
    omega
  have maps : Set.MapsTo g (↑(Finset.range p)) (↑(Finset.range (p-1))) := by
    intro x hx
    have := bound x (Finset.mem_range.mp hx)
    apply Finset.mem_range.mpr
    unfold g
    omega
  obtain ⟨x,hx,y,hy,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard maps
  have hx' := Finset.mem_range.mp hx
  have hy' := Finset.mem_range.mp hy
  have eq : f x / p = f y / p := by
    have := (bound x hx').1
    have ht := (bound y hy').1
    unfold g at he
    omega
  apply hne
  apply inj x y hx' hy'
  exact (Nat.div_mul_cancel (good x hx').2.1).symm.trans
    ((congrArg (· * p) eq).trans (Nat.div_mul_cancel (good y hy').2.1))

/-- Before the first term with factors p and q > p, every positive
multiple of p up to and including p² has appeared. -/
theorem beforeMix {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (hpt : p ∣ a t)
    (large : ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a t)
    (clean : ∀ i : ℕ, 0 < i → i < t → p ∣ a i → ∀ q : ℕ, q.Prime → q ∣ a i → q ≤ p)
    (m : ℕ) (hm : 0 < m) (hmp : m ≤ p) :
    ∃ i, 0 < i ∧ i < t ∧ a i = p*m := by
  classical
  by_contra miss
  obtain ⟨q,hq,hpq,hqt⟩ := large
  have pp := hp.two_le
  have hp2 : p*p < a t := (Nat.mul_lt_mul_of_pos_left hpq hp.pos).trans_le
    (Nat.le_of_dvd (positive ht) (Nat.Prime.dvd_mul_of_dvd_ne hpq.ne hp hq hpt hqt))
  have ht4 : 4 ≤ t := by
    by_contra! h
    rw [young t (by omega)] at hp2
    nlinarith
  obtain ⟨d,hd,hs,_,hdz,hg⟩ := (rule t ht4).2.2
  have hmb := Nat.mul_le_mul_left p hmp
  have hn : ¬ d ∣ p := fun h => miss
    (hg _ (Nat.mul_pos hp.pos hm) (dvd_mul_of_dvd_left h m) (hmb.trans_lt hp2))
  obtain ⟨hdp,_,hprev⟩ := hs.resolve_left (fun e => hn (e ▸ one_dvd _))
  obtain ⟨u,hu,hdu,hqu,hpu,huz⟩ :=
    strip hp hq hpq hdp (fun e => hn (by rw [e])) hpt hqt hdz
  obtain ⟨b,hb,hbp,hbs,first⟩ := anchor hp
  have locate (k : ℕ) : ∃ j, 0 < k → k < p → 0 < j ∧ j+1 < t ∧ a j = u*k := by
    by_cases h : 0 < k ∧ k < p
    · have hl := (Nat.mul_lt_mul_of_pos_left h.2 hu).trans_le (Nat.le_of_dvd (positive ht) huz)
      obtain ⟨j,hj,hjt,he⟩ := hg _ (Nat.mul_pos hu h.1) (dvd_mul_of_dvd_left hdu k) hl
      have hne : j ≠ t-1 := by
        intro hj'
        apply hprev
        rw [← hj', he]
        exact dvd_mul_of_dvd_left hdu _
      exact ⟨j,fun _ _ => ⟨hj,by omega,he⟩⟩
    exact ⟨0,fun h1 h2 => (h ⟨h1,h2⟩).elim⟩
  choose J hJ using locate
  have earlier (k : ℕ) (hk : 0 < k) (hk' : k < p) : b < J k := by
    obtain ⟨hj,_,he⟩ := hJ k hk hk'
    exact first _ hj ⟨q,hq,hpq,by rw [he]; exact dvd_mul_of_dvd_left hqu _⟩
  let F (k : ℕ) := if k = 0 then b else J k + 1
  have later (k : ℕ) (hk : 0 < k) (hk' : k < p) : b < F k := by
    simp only [F, if_neg hk.ne']
    exact (earlier k hk hk').trans (Nat.lt_succ_self _)
  have fpos (k : ℕ) (hk : k < p) : 0 < F k := by
    unfold F
    split <;> omega
  apply noRoom hp (fun k => a (F k))
  · intro k hkp
    refine ⟨positive (fpos k hkp), ?_⟩
    by_cases hk : k = 0
    · simp only [F,hk,if_true]
      exact ⟨hbp,hbs⟩
    have h0 : 0 < k := by omega
    obtain ⟨_,hjt,he⟩ := hJ k h0 hkp
    have hfree : ¬ p ∣ a (J k) := by
      rw [he]
      exact fun h => (hp.dvd_mul.mp h).elim hpu (fun dv => hkp.not_ge (Nat.le_of_dvd h0 dv))
    obtain ⟨hdiv,greedy⟩ := forceGap hp hb hbp (earlier k h0 hkp) hfree
      (fun i hi hij => clean i hi (by omega))
    simp only [F, if_neg hk]
    refine ⟨hdiv,?_⟩
    have hlt : a (J k+1) < p*m := by
      rcases lt_trichotomy (a (J k+1)) (p*m) with h|h|h
      · exact h
      · exact (miss ⟨_,Nat.succ_pos _,hjt,h⟩).elim
      obtain ⟨i,hi,hil,hv⟩ := greedy _ (Nat.mul_pos hp.pos hm) (dvd_mul_right _ _) h
      exact (miss ⟨i,hi,hil.trans hjt,hv⟩).elim
    exact hlt.trans_le hmb
  · intro i j hi hj he
    have eq := distinct (fpos i hi) (fpos j hj) he
    by_cases hi0 : i = 0
    · by_contra hne
      have := later j (by omega) hj
      rw [show F i = b by simp [F,hi0]] at eq
      omega
    by_cases hj0 : j = 0
    · have := later i (by omega) hi
      rw [show F j = b by simp [F,hj0]] at eq
      omega
    simp only [F, if_neg hi0, if_neg hj0, Nat.succ.injEq] at eq
    obtain ⟨_,_,e1⟩ := hJ i (by omega) hi
    obtain ⟨_,_,e2⟩ := hJ j (by omega) hj
    have je : J i = J j := by omega
    exact Nat.eq_of_mul_eq_mul_left hu (e1.symm.trans ((congrArg a je).trans e2))

theorem column {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : 0 < m) (hmp : m ≤ p) :
    ∃ i, 0 < i ∧ a i = p*m := by
  classical
  have ex := mixed_exists hp
  obtain ⟨ht,hpt,hbig⟩ := Nat.find_spec ex
  have hclean (i : ℕ) (hi : 0 < i) (hit : i < Nat.find ex) (hd : p ∣ a i)
      (q : ℕ) (hq : q.Prime) (hdiv : q ∣ a i) : q ≤ p :=
    le_of_not_gt (fun h => Nat.find_min ex hit ⟨hi,hd,q,hq,h,hdiv⟩)
  obtain ⟨i,h,_,hv⟩ := beforeMix hp ht hpt hbig hclean m hm hmp
  exact ⟨i,h,hv⟩

/-!
Two return questions. Consider the primes dividing a i but not its successor.
A turn is free when there are none. Otherwise the largest one is selected.
For a fixed p only consider indices with a i at least p². This cutoff matters:
the square already gives us one such turn that selects p or is free.

H1 asks for another opportunity after a turn selecting p. H2 asks what
happens after a last free turn. Neither asks which value the algorithm emits.
-/

/-- Return from a turn selecting p, allowing a free turn as a return. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i : ℕ, 2 ≤ i → p*p ≤ a i →
    p ∣ a i → (¬ p ∣ a (i+1)) →
    (∀ q : ℕ, q.Prime → q ∣ a i → (¬ q ∣ a (i+1)) → q ≤ p) →
    ∃ j > i, p*p ≤ a j ∧
      ∀ q : ℕ, q.Prime → q ∣ a j → (¬ q ∣ a (j+1)) →
        p ∣ a j ∧ (¬ p ∣ a (j+1)) ∧ q ≤ p

/-- After the last free turn above the cutoff there is still a turn selecting p. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i : ℕ, 2 ≤ i → p*p ≤ a i →
    (∀ q : ℕ, q.Prime → q ∣ a i → q ∣ a (i+1)) →
    (∀ k > i, p*p ≤ a k → ∃ q : ℕ, q.Prime ∧ q ∣ a k ∧ ¬ q ∣ a (k+1)) →
    ∃ j > i, p*p ≤ a j ∧ p ∣ a j ∧ (¬ p ∣ a (j+1)) ∧
      ∀ q : ℕ, q.Prime → q ∣ a j → (¬ q ∣ a (j+1)) → q ≤ p

lemma opportunity (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ i : ℕ, 2 ≤ i ∧ N < i ∧ p*p ≤ a i ∧
      ∀ q : ℕ, q.Prime → q ∣ a i → (¬ q ∣ a (i+1)) →
        p ∣ a i ∧ (¬ p ∣ a (i+1)) ∧ q ≤ p := by
  classical
  let R (i : ℕ) := 2 ≤ i ∧ p*p ≤ a i ∧
    ∀ q : ℕ, q.Prime → q ∣ a i → (¬ q ∣ a (i+1)) →
      p ∣ a i ∧ (¬ p ∣ a (i+1)) ∧ q ≤ p
  have seed : ∃ i, R i := by
    obtain ⟨i,hi,he⟩ := column hp p hp.pos le_rfl
    have hi' : 2 ≤ i := by
      by_contra! h
      have he' := young i (by omega)
      have := hp.two_le
      nlinarith
    refine ⟨i,hi',he.ge,fun q hq hd hn => ?_⟩
    rw [he] at hd
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      ((hq.dvd_mul.mp hd).elim id id)
    subst q
    exact ⟨by rw [he]; exact dvd_mul_right _ _,hn,le_rfl⟩
  have later (i : ℕ) (hr : R i) : ∃ j > i, R j := by
    obtain ⟨hi,hb,h⟩ := hr
    by_cases has : ∃ q : ℕ, q.Prime ∧ q ∣ a i ∧ ¬ q ∣ a (i+1)
    · obtain ⟨q,hq,hd,hn⟩ := has
      obtain ⟨hpa,hpn,_⟩ := h q hq hd hn
      obtain ⟨j,hj,hs,hj'⟩ := h1 p hp i hi hb hpa hpn
        (fun r hpr hdr hnr => (h r hpr hdr hnr).2.2)
      exact ⟨j,hj,by omega,hs,hj'⟩
    have free (q : ℕ) (hq : q.Prime) (hd : q ∣ a i) : q ∣ a (i+1) :=
      Classical.byContradiction fun hn => has ⟨q,hq,hd,hn⟩
    by_cases last : ∀ k > i, p*p ≤ a k → ∃ q : ℕ, q.Prime ∧ q ∣ a k ∧ ¬ q ∣ a (k+1)
    · obtain ⟨j,hj,hs,hd,hn,hm⟩ := h2 p hp i hi hb free last
      exact ⟨j,hj,by omega,hs,fun r hpr hdr hnr => ⟨hd,hn,hm r hpr hdr hnr⟩⟩
    push Not at last
    obtain ⟨j,hj,hs,hf⟩ := last
    exact ⟨j,hj,by omega,hs,fun r hpr hdr hnr => (hnr (hf r hpr hdr)).elim⟩
  have reachable (n : ℕ) : ∃ i, n < i ∧ R i := by
    induction n with
    | zero =>
      obtain ⟨i,h⟩ := seed
      exact ⟨i,by have := h.1; omega,h⟩
    | succ n ih =>
      obtain ⟨i,hi,h⟩ := ih
      obtain ⟨j,hj,hj'⟩ := later i h
      exact ⟨j,by omega,hj'⟩
  obtain ⟨i,hi,hr⟩ := reachable N
  exact ⟨i,hr.1,hi,hr.2⟩

theorem main : H1 → H2 → OMA.R_oeis_a362631_R1.H1 := by
  intro h1 h2 m hm
  by_cases h : m = 1
  · exact ⟨1,by decide,(young 1 (by decide)).trans h.symm⟩
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨n,hn⟩ := escape m
  obtain ⟨i,hi,hni,_,hr⟩ := opportunity h1 h2 hp n
  obtain ⟨d,_,hs,hmx,_,hg⟩ := (rule (i+2) (by omega)).2.2
  rw [Nat.add_sub_cancel, show i+2-1 = i+1 by omega] at hs hmx
  have hdm : d ∣ m := by
    rcases hs with e | ⟨hd,hdi,hdn⟩
    · rw [e]; exact one_dvd _
    obtain ⟨hpa,hpn,hdp⟩ := hr d hd hdi hdn
    have eq := le_antisymm hdp (hmx p hp (positive (by omega)).ne' hpa hpn)
    rwa [eq]
  obtain ⟨j,hj,_,he⟩ := hg m hm hdm (hn _ (by omega))
  exact ⟨j,hj,he⟩
end OMA.R_oeis_a362631_R1_H1_R1
