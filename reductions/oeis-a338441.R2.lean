import OMAStatements.S_oeis_a338441

-- Reduction oeis-a338441.R2 of OEIS A338441
-- Credit: @YhuiYin
-- Source: https://oeis.org/A338441
-- The order is the ordinary numerical order on the range.
-- We first prove without any reduction hypothesis that every squarefree
-- number divides arbitrarily late terms. We then minimize such a multiple
-- and distinguish the three positions of an excess prime in its run.

namespace OMA.R_oeis_a338441_R2
open OMA.S_oeis_a338441

section
theorem sfProduct {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have hp := h p (Finset.mem_insert_self ..)
    have hs : ∀ a ∈ s, Nat.Prime a := fun a ha => h _ (Finset.mem_insert_of_mem ha)
    have he := ih hs
    rw [Finset.prod_insert hn, Nat.squarefree_mul_iff]
    refine ⟨hp.coprime_iff_not_dvd.mpr (fun hd => hn ?_), hp.squarefree, he⟩
    have hx := Nat.mem_primeFactors.mpr ⟨hp,hd,he.ne_zero⟩
    rwa [Nat.primeFactors_prod hs] at hx

theorem stepExist (b : ℕ → ℕ) (i : ℕ) (hi : 0 < i) :
    ∃ v : ℕ, Squarefree v ∧ (∀ j < i, b j ≠ v) ∧
    ∀ p ∈ (b (i-1)).primeFactors,
      (p ∈ v.primeFactors ↔ ¬ (3 ≤ i ∧ p ∈ (b (i-2)).primeFactors ∧ p ∈ (b (i-3)).primeFactors)) := by
  let S := (b (i-1)).primeFactors.filter fun p =>
    ¬ (3 ≤ i ∧ p ∈ (b (i-2)).primeFactors ∧ p ∈ (b (i-3)).primeFactors)
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes ((Finset.range i).sup b + 1)
  have no (j : ℕ) (hj : j < i) : q ∉ (b j).primeFactors := by
    intro H
    have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp H).2.2)
      (Nat.dvd_of_mem_primeFactors H)
    have hs : b j ≤ (Finset.range i).sup b := Finset.le_sup (Finset.mem_range.mpr hj)
    omega
  have allP : ∀ p ∈ insert q S, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact hprime
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  refine ⟨_, sfProduct allP, ?_, ?_⟩
  · intro j hj e
    apply no j hj
    rw [e, Nat.primeFactors_prod allP]
    exact Finset.mem_insert_self ..
  · intro p hp
    have ne : p ≠ q := by rintro rfl; exact no _ (by omega) hp
    rw [Nat.primeFactors_prod allP]
    simp [ne, S, hp]
end

section
theorem greedyBound {f : ℕ → ℕ} (hf : IsLexMin f) {n v : ℕ}
    (hv : Squarefree v) (hu : ∀ j < n, f j ≠ v)
    (hc : 0 < n → ∀ p ∈ (f (n-1)).primeFactors, (p ∈ v.primeFactors ↔ p ∈ (f n).primeFactors)) :
    f n ≤ v := by
  classical
  let I : (i : ℕ) → ((j : ℕ) → j < i → ℕ) → ℕ :=
    fun i z => if h : n < i then
      Classical.choose (stepExist (fun j => if hj : j < i then z j hj else 0) i (by omega))
      else if i = n then v else f i
  let g := Nat.strongRec (motive := fun _ => ℕ) I
  have front (i : ℕ) (hi : i < n) : g i = f i := by
    change Nat.strongRec (motive := fun _ => ℕ) I i = _
    rw [Nat.strongRec_eq]
    simp [I, not_lt.mpr (le_of_lt hi), ne_of_lt hi]
  have mid : g n = v := by
    change Nat.strongRec (motive := fun _ => ℕ) I n = _
    rw [Nat.strongRec_eq]
    simp [I]
  have aft (i : ℕ) (hi : n < i) :
      Squarefree (g i) ∧ (∀ j < i, g j ≠ g i) ∧
        ∀ p ∈ (g (i-1)).primeFactors, (p ∈ (g i).primeFactors ↔
          ¬(3 ≤ i ∧ p ∈ (g (i-2)).primeFactors ∧ p ∈ (g (i-3)).primeFactors)) := by
    let b := fun j => if j < i then g j else 0
    have e : g i = Classical.choose (stepExist b i (by omega)) := by
      change Nat.strongRec (motive := fun _ => ℕ) I i = _
      rw [Nat.strongRec_eq]
      dsimp only [I]
      rw [dif_pos hi]
    have H := Classical.choose_spec (stepExist b i (by omega))
    rw [← e] at H
    refine ⟨H.1, fun j hj => ?_, ?_⟩
    · simpa [b,hj] using H.2.1 j hj
    · simpa [b, show i-1 < i by omega, show i-2 < i by omega, show i-3 < i by omega] using H.2.2
  have sf (i : ℕ) : Squarefree (g i) := by
    rcases lt_trichotomy i n with hi|rfl|hi
    · rw [front _ hi]; exact hf.1.2.1 i
    · rw [mid]; exact hv
    · exact (aft _ hi).1
  have inj (i j : ℕ) (h : i < j) : g i ≠ g j := by
    rcases lt_trichotomy j n with hj|rfl|hj
    · rw [front j hj, front i (by omega)]
      exact hf.1.1.ne (ne_of_lt h)
    · rw [mid, front i h]; exact hu i h
    · exact (aft _ hj).2.1 _ h
  have val : Valid g := by
    refine ⟨fun i j e => le_antisymm (le_of_not_gt fun h => inj j i h e.symm)
      (le_of_not_gt fun h => inj i j h e),sf,?_⟩
    intro p hp s hs hprev
    have mem (i : ℕ) : p ∈ (g i).primeFactors ↔ p ∣ g i := by
      simp [Nat.mem_primeFactors,hp,(sf i).ne_zero]
    have carry (i : ℕ) (h : s < i) (hi3 : i ≤ s+3) (h1 : p ∣ g (i-1)) (h2 : i = s+3 → p ∣ g (s+1)) :
        p ∣ g i ↔ i ≤ s+2 := by
      by_cases hi : i ≤ n
      · have hs' := hs
        rw [front s (by omega)] at hs'
        have hp' : s = 0 ∨ ¬ p ∣ f (s-1) := by
          rw [front (s-1) (by omega)] at hprev
          exact hprev
        have hr := hf.1.2.2 p hp s hs' hp'
        have eq : p ∣ g i ↔ p ∣ f i := by
          rcases hi.eq_or_lt with rfl|hlt
          · rw [← mem,mid,hc (by omega) p (by rw [← front (i-1) (by omega),mem]; exact h1)]
            simp [Nat.mem_primeFactors,hp,(hf.1.2.1 i).ne_zero]
          · rw [front i hlt]
        rw [eq]
        rcases show i = s+1 ∨ i = s+2 ∨ i = s+3 by omega with rfl|rfl|rfl
        · exact iff_of_true hr.1 (by omega)
        · exact iff_of_true hr.2.1 (by omega)
        · exact iff_of_false hr.2.2 (by omega)
      · rw [← mem, (aft _ (by omega)).2.2 p ((mem _).mpr h1),mem,mem]
        rcases show i = s+1 ∨ i = s+2 ∨ i = s+3 by omega with rfl|rfl|rfl
        · rw [show s+1-2=s-1 by omega]; exact iff_of_true (fun z => hprev.resolve_left (by omega) z.2.1) (by omega)
        · rw [show s+2-3=s-1 by omega]; exact iff_of_true (fun z => hprev.resolve_left (by omega) z.2.2) (by omega)
        · rw [show s+3-3=s by omega,show s+3-2=s+1 by omega]; exact iff_of_false (fun z => z ⟨by omega,h2 rfl,hs⟩) (by omega)
    have h1 := (carry (s+1) (by omega) (by omega) (by simpa using hs) (by omega)).mpr (by omega)
    have h2 := (carry (s+2) (by omega) (by omega) (by simpa using h1) (by omega)).mpr (by omega)
    exact ⟨h1,h2,fun he => (by omega : ¬ s+3 ≤ s+2)
      ((carry (s+3) (by omega) (by omega) (by simpa using h2) (fun _ => h1)).mp he)⟩
  exact le_of_not_gt (fun e => hf.2 g val ⟨n,front,by rwa [mid]⟩)
end

section
variable {f : ℕ → ℕ} {i j p q : ℕ}

theorem earlier (hf : IsLexMin f) (_hi : 0 < i) {v : ℕ} (hv : Squarefree v)
    (lt : v < f i)
    (eqv : ∀ t : ℕ, Nat.Prime t → t ∣ f (i-1) → (t ∣ v ↔ t ∣ f i)) :
    ∃ j < i, f j = v := by
  by_contra! no
  refine (Nat.not_le_of_lt lt) (greedyBound hf hv no ?_)
  intro _ t ht
  have h := Nat.prime_of_mem_primeFactors ht
  simp [Nat.mem_primeFactors,h,hv.ne_zero,(hf.1.2.1 i).ne_zero,eqv t h (Nat.dvd_of_mem_primeFactors ht)]

theorem dropPrime (hf : IsLexMin f) (hi : 0 < i) (hp : p.Prime)
    (hd : p ∣ f i) (hnew : ¬ p ∣ f (i-1)) :
    ∃ v, f i = p*v ∧ Squarefree v ∧ (∃ j < i, f j = v) ∧
      ∀ s : ℕ, s.Prime → s < p → ¬ s ∣ f (i-1) → ¬ s ∣ v →
        ∃ j < i, f j = s*v := by
  obtain ⟨v,e⟩ := hd
  have hs := hf.1.2.1 i
  rw [e] at hs
  have hv := hs.of_mul_right
  have ht (t : ℕ) (ht : t.Prime) (hd : t ∣ f (i-1)) :
      (t ∣ v ↔ t ∣ f i) := by
    have htp : ¬ t ∣ p := fun h => hnew ((hp.dvd_iff_eq ht.ne_one).mp h ▸ hd)
    rw [e, ht.dvd_mul, or_iff_right htp]
  refine ⟨v,e,hv,earlier hf hi hv ?_ ht,?_⟩
  · rw [e]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hv.ne_zero) hp.one_lt
  · intro s hsp hlt hno hnv
    have hsq := Nat.squarefree_mul_iff.mpr ⟨hsp.coprime_iff_not_dvd.mpr hnv,hsp.squarefree,hv⟩
    apply earlier hf hi hsq
    · rw [e]
      exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hv.ne_zero)
    intro t htp htd
    have hts : ¬ t ∣ s := fun h => hno ((hsp.dvd_iff_eq htp.ne_one).mp h ▸ htd)
    rw [htp.dvd_mul,or_iff_right hts,ht t htp htd]

theorem noFour (hf : Valid f) (hp : p.Prime) (a : p ∣ f i) (b : p ∣ f (i+1))
    (c : p ∣ f (i+2)) : ¬ p ∣ f (i+3) := by
  induction i with
  | zero => exact (hf.2.2 _ hp 0 a (.inl rfl)).2.2
  | succ i ih =>
    by_cases he : p ∣ f i
    · exact (ih he a b c).elim
    exact (hf.2.2 _ hp (i+1) a (.inr he)).2.2

theorem startOnly (hf : IsLexMin f) (hi : 0 < i) (hq : q.Prime)
    (hqi : q ∣ f i) (fresh : ∀ k < i, ¬ q ∣ f k)
    (hp : p.Prime) (hd : p ∣ f i) (hne : p ≠ q) : p ∣ f (i-1) := by
  by_contra h
  obtain ⟨v,e,_,⟨j,hj,ej⟩,_⟩ := dropPrime hf hi hp hd h
  rw [e] at hqi
  apply fresh j hj
  rw [ej]
  exact ((hq.dvd_mul.mp hqi).resolve_left (fun h => hne ((hp.dvd_iff_eq hq.ne_one).mp h)))

theorem onlyCommon (hf : IsLexMin f) (hi : 0 < i) (hq : q.Prime)
    (hqi : q ∣ f i) (fresh : ∀ k < i, ¬ q ∣ f k)
    (hp : p.Prime) (a : p ∣ f i) (b : p ∣ f (i+1)) (c : p ∣ f (i+2)) : p = q := by
  by_contra hne
  have h := noFour hf.1 hp (startOnly hf hi hq hqi fresh hp a hne)
  rw [show i-1+1=i by omega,show i-1+2=i+1 by omega,show i-1+3=i+2 by omega] at h
  exact h a b c
end

section
variable {f : ℕ → ℕ} {i j p q s : ℕ}

theorem newBound (hf : IsLexMin f) (hi : 0 < i) (hq : q.Prime) (big : 3 < q)
    (hqi : q ∣ f i) (fresh : ∀ k < i, ¬ q ∣ f k)
    (hj : i < j) (hj2 : j ≤ i+2) (hqj : q ∣ f j)
    (hp : p.Prime) (hd : p ∣ f j) (hnew : ¬ p ∣ f (j-1)) (hpq : p ≠ q)
    (hs : s.Prime) (hsq : s ≠ q) (hno : ¬ s ∣ f (j-1)) :
    p ≤ max 3 s := by
  by_contra! hlt
  have h3 : 3 < p := by omega
  have hsp : s < p := by omega
  obtain ⟨v,e,hv,⟨k,hk,ek⟩,replace⟩ := dropPrime hf (by omega) hp hd hnew
  have hqv : q ∣ v := by
    rw [e] at hqj
    exact (hq.dvd_mul.mp hqj).resolve_left (fun h => hpq ((hp.dvd_iff_eq hq.ne_one).mp h))
  have ik : i ≤ k := le_of_not_gt (fun h => fresh k h (ek.symm ▸ hqv))
  have hnv : ¬ s ∣ v := by
    intro hsv
    have hsj : s ∣ f j := by rw [e]; exact dvd_mul_of_dvd_right hsv p
    obtain ⟨w,ew,_,⟨t,ht,et⟩,_⟩ := dropPrime hf (by omega) hs hsj hno
    have hpw : p ∣ w := by
      rw [ew] at hd
      exact (hp.dvd_mul.mp hd).resolve_left (fun h => (ne_of_lt hsp) ((hs.dvd_iff_eq hp.ne_one).mp h))
    have hqw : q ∣ w := by
      rw [ew] at hqj
      exact (hq.dvd_mul.mp hqj).resolve_left (fun h => hsq ((hs.dvd_iff_eq hq.ne_one).mp h))
    have it : i ≤ t := le_of_not_gt (fun h => fresh t h (et.symm ▸ hqw))
    have kt : k ≠ j-1 := by rintro he; rw [← he, ek] at hno; exact hno hsv
    have tt : t ≠ j-1 := by rintro he; rw [← he, et] at hnew; exact hnew hpw
    have eq : v = w := by rw [← ek, ← et,show k=t by omega]
    rw [eq] at e
    have : p = s := Nat.mul_right_cancel (Nat.pos_of_ne_zero (hf.1.2.1 t).ne_zero)
      (by rw [et,← e,← ew])
    omega
  obtain ⟨l,hl,el⟩ := replace s hs hsp hno hnv
  have il : i ≤ l := le_of_not_gt (fun h => fresh l h (by rw [el]; exact dvd_mul_of_dvd_right hqv s))
  have ll : l ≠ j-1 := by rintro he; rw [← he, el] at hno; exact hno (dvd_mul_right ..)
  have kl : k ≠ l := by rintro rfl; rw [ek] at el; exact hnv (by rw [el]; exact dvd_mul_right ..)
  have je : j = i+2 := by omega
  have e0 : f i = s*v := by rwa [show i=l by omega]
  have e1 : f (i+1) = v := by rwa [show i+1=k by omega]
  have e2 : f (i+2) = p*v := by rwa [← je]
  have onlyV (a : ℕ) (ha : a.Prime) (had : a ∣ v) : a = q := by
    apply onlyCommon hf hi hq hqi fresh ha
    · rw [e0]; exact dvd_mul_of_dvd_right had _
    · rwa [e1]
    · rw [e2]; exact dvd_mul_of_dvd_right had _
  obtain ⟨r,hr,hr3,hrs⟩ : ∃ r : ℕ, r.Prime ∧ r ≤ 3 ∧ r ≠ s := by
    by_cases h2 : s = 2
    · exact ⟨3,by decide,by decide,by omega⟩
    · exact ⟨2,by decide,by decide,Ne.symm h2⟩
  have hnrv : ¬ r ∣ v := fun h => (by omega : r ≠ q) (onlyV r hr h)
  obtain ⟨t,ht,et⟩ := replace r hr (by omega) (by rw [show j-1=i+1 by omega,e1]; exact hnrv) hnrv
  have it : i ≤ t := le_of_not_gt (fun h => fresh t h (by rw [et]; exact dvd_mul_of_dvd_right hqv r))
  have nt : t ≠ i+1 := by
    intro he
    rw [he,e1] at et
    exact hnrv (by rw [et]; exact dvd_mul_right ..)
  rw [show t=i by omega,e0] at et
  exact hrs (Nat.mul_right_cancel (Nat.pos_of_ne_zero hv.ne_zero) et.symm)
end

section
variable {f : ℕ → ℕ} {i q : ℕ}

/-- A large prime's first block forces a bounded menu three slots later. -/
theorem force (hf : IsLexMin f) (hi : 0 < i) (hq : q.Prime)
    (hqi : q ∣ f i) (fresh : ∀ k < i, ¬ q ∣ f k)
    {L x : ℕ} (hL : 3 ≤ L) (big : L < q) (hsq : Squarefree x)
    (hqX : ¬ q ∣ x) (cover : ∀ p : ℕ, p.Prime → p ≤ L → p ∣ x)
    (gap : ∀ j : ℕ, i ≤ j → j ≤ i+1 → ∃ s : ℕ, s.Prime ∧ s ≤ L ∧ ¬ s ∣ f j)
    (miss : x ∉ Set.range f) : f (i+3) ≤ x := by
  obtain ⟨h1,h2,h3⟩ := hf.1.2.2 q hq i hqi (.inr (fresh _ (by omega)))
  have hb (j : ℕ) (hj : i < j) (hj2 : j ≤ i+2) (hqj : q ∣ f j)
      (p : ℕ) (hp : p.Prime) (hd : p ∣ f j) (hn : ¬p ∣ f (j-1)) (ne : p ≠ q) : p ≤ L := by
    obtain ⟨s,hs,hl,ha⟩ := gap (j-1) (by omega) (by omega)
    exact (newBound hf hi hq (by omega) hqi fresh hj hj2 hqj hp hd hn ne hs (by omega) ha).trans
      (max_le hL hl)
  refine greedyBound hf hsq (fun j _ e => miss ⟨j,e⟩) ?_
  intro _ p hm
  rw [show i+3-1=i+2 by omega] at hm
  have hp := Nat.prime_of_mem_primeFactors hm
  have hd := Nat.dvd_of_mem_primeFactors hm
  suffices (p ∣ x ↔ p ∣ f (i+3)) by
    simp [Nat.mem_primeFactors,hp,hsq.ne_zero,(hf.1.2.1 (i+3)).ne_zero,this]
  by_cases eq : p = q
  · subst p; exact iff_of_false hqX h3
  by_cases ha : p ∣ f (i+1)
  · have hn : ¬p ∣ f i := fun h => eq (onlyCommon hf hi hq hqi fresh hp h ha hd)
    have start : ¬p ∣ f (i+1-1) := by simpa using hn
    have small := hb (i+1) (by omega) (by omega) h1 p hp ha start eq
    exact iff_of_true (cover p hp small) (hf.1.2.2 p hp (i+1) ha (.inr start)).2.1
  · have start : ¬p ∣ f (i+2-1) := by simpa using ha
    have small := hb (i+2) (by omega) (by omega) h2 p hp hd start eq
    exact iff_of_true (cover p hp small) (hf.1.2.2 p hp (i+2) hd (.inr start)).1

theorem escape (hf : Valid f) (x : ℕ) : ∃ N, ∀ i ≥ N, x < f i := by
  classical
  have h (y : ℕ) : ∃ N, ∀ i ≥ N, f i ≠ y := by
    by_cases he : ∃ k, f k = y
    · obtain ⟨k,rfl⟩ := he
      exact ⟨k+1,fun i hi e => (by omega : i ≠ k) (hf.1 e)⟩
    exact ⟨0,fun i _ e => he ⟨i,e⟩⟩
  choose N hN using h
  refine ⟨(Finset.range (x+1)).sup N,fun i hi => ?_⟩
  by_contra! hle
  exact hN (f i) i ((Finset.le_sup (f := N) (Finset.mem_range.mpr (by omega : f i < x+1))).trans hi) rfl

theorem debut (hf : Valid f) (N L : ℕ) :
    ∃ i q : ℕ, N < i ∧ q.Prime ∧ L < q ∧ q ∣ f i ∧ ∀ k < i, ¬ q ∣ f k := by
  classical
  let B := max L ((Finset.range (N+1)).sup f)
  let T := (Finset.range (B+1)).filter Nat.Prime
  obtain ⟨m,hm⟩ := escape hf (∏ p ∈ T, p)
  obtain ⟨q,hq,hb⟩ : ∃ q ∈ (f m).primeFactors, B < q := by
    by_contra! h
    have sub : (f m).primeFactors ⊆ T := fun q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (h q hq)),Nat.prime_of_mem_primeFactors hq⟩
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => p) sub
    rw [Nat.prod_primeFactors_of_squarefree (hf.2.1 m)] at hd
    have ht : 0 < ∏ p ∈ T, p :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    exact (not_le_of_gt (hm m le_rfl)) (Nat.le_of_dvd ht hd)
  have ex : ∃ i, q ∣ f i := ⟨m,Nat.dvd_of_mem_primeFactors hq⟩
  let i := Nat.find ex
  have hqi : q ∣ f i := Nat.find_spec ex
  refine ⟨i,q,?_,Nat.prime_of_mem_primeFactors hq,lt_of_le_of_lt (le_max_left ..) hb,hqi,
    fun k hk h => (Nat.not_le_of_lt hk) (Nat.find_min' ex h)⟩
  by_contra! hi
  have ub : f i ≤ (Finset.range (N+1)).sup f :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  exact (not_le_of_gt hb) ((Nat.le_of_dvd (Nat.pos_of_ne_zero (hf.2.1 i).ne_zero) hqi).trans
    (ub.trans (le_max_right ..)))
end

section
variable {f : ℕ → ℕ}

theorem subsetDiv {d v : ℕ} (hs : Squarefree d)
    (incl : ∀ p, Nat.Prime p → p ∣ d → p ∣ v) : d ∣ v := by
  by_cases he : v = 0
  · simp [he]
  have sub : d.primeFactors ⊆ v.primeFactors := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨h,incl p h (Nat.dvd_of_mem_primeFactors hp),he⟩
  have hd := (Nat.prod_primeFactors_dvd_iff he).mpr sub
  rwa [Nat.prod_primeFactors_of_squarefree hs] at hd

/-- For every fixed squarefree d, arbitrarily late terms are divisible by d. -/
theorem multiples (hf : IsLexMin f) {d : ℕ} (hs : Squarefree d) (N : ℕ) :
    ∃ i ≥ N, d ∣ f i := by
  classical
  by_contra! absent
  let L := max 3 d
  let B := max L ((Finset.range N).sup f)
  obtain ⟨r,hr,hpr⟩ := Nat.exists_infinite_primes (B+1)
  let S := insert r ((Finset.range (L+1)).filter Nat.Prime)
  have allP : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact hpr
    exact (Finset.mem_filter.mp h).2
  let x := ∏ p ∈ S, p
  have sx : Squarefree x := sfProduct allP
  have fac : x.primeFactors = S := Nat.primeFactors_prod allP
  have co (p : ℕ) (hp : p.Prime) (pl : p ≤ L) : p ∣ x :=
    Nat.dvd_of_mem_primeFactors (by rw [fac]; exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩))
  have dx : d ∣ x := subsetDiv hs (fun p hp hd =>
    co p hp ((Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd).trans (le_max_right ..)))
  have rx : r ∣ x := Nat.dvd_of_mem_primeFactors (by rw [fac]; exact Finset.mem_insert_self ..)
  have miss : x ∉ Set.range f := by
    rintro ⟨j,hj⟩
    by_cases h : N ≤ j
    · exact absent j h (hj.symm ▸ dx)
    have u : f j ≤ (Finset.range N).sup f := Finset.le_sup (Finset.mem_range.mpr (by omega))
    have v : r ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero sx.ne_zero) rx
    have w : (Finset.range N).sup f ≤ B := le_max_right ..
    omega
  obtain ⟨n,hn⟩ := escape hf.1 x
  obtain ⟨i,q,hi,hq,hb,hqi,fr⟩ := debut hf.1 (max n N) (max L x)
  have hqx : ¬q ∣ x := fun h => (by omega : ¬ q ≤ x)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero sx.ne_zero) h)
  apply (not_le_of_gt (hn (i+3) (by omega)))
  refine force hf (by omega) hq hqi fr (L := L) (le_max_left ..) (by omega) sx hqx co ?_ miss
  intro j hj _
  by_contra! hu
  exact absent j (by omega) (subsetDiv hs fun p hp hd =>
    hu p hp ((Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd).trans (le_max_right ..)))
end

variable {f : ℕ → ℕ} {i p v : ℕ}

theorem firstOne (hf : IsLexMin f) : f 0 = 1 := by
  have h : f 0 ≤ 1 := greedyBound hf squarefree_one (by intro j hj; omega) (by intro h; omega)
  have hn := (hf.1.2.1 0).ne_zero
  omega

/-- If p is the only prime ending its run here, removing it gives the
least possible continuation, unless this value has already occurred. -/
theorem endAlone (hf : IsLexMin f) (hp : p.Prime) (he : f i = p*v)
    (stop : ¬p ∣ f (i+1)) (others : ∀ r : ℕ, r.Prime → r ∣ v → r ∣ f (i+1)) :
    ∃ j, f j = v := by
  have hs := hf.1.2.1 i
  rw [he] at hs
  have hv := hs.of_mul_right
  have hd := subsetDiv hv others
  by_contra! no
  have hu : f (i+1) ≤ v := by
    refine greedyBound hf hv (fun j _ => no j) ?_
    intro _ r hr
    rw [show i+1-1=i by omega,he] at hr
    have h := Nat.prime_of_mem_primeFactors hr
    have hr' : r ∣ v ↔ r ∣ f (i+1) := by
      refine ⟨others r h,fun h1 => ?_⟩
      rcases h.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr) with h2|h2
      · have eq := (hp.dvd_iff_eq h.ne_one).mp h2
        exact (stop (eq.symm ▸ h1)).elim
      exact h2
    simp [Nat.mem_primeFactors,h,hv.ne_zero,(hf.1.2.1 _).ne_zero,hr']
  exact no (i+1) (le_antisymm hu (Nat.le_of_dvd (Nat.pos_of_ne_zero (hf.1.2.1 _).ne_zero) hd))

/-- For a prime in the middle of a run, a sufficiently small preceding
multiple of the quotient already forces a descent. -/
theorem fromPrev (hf : IsLexMin f) (hp : p.Prime) (h0 : p ∣ f i)
    (he : f (i+1) = p*v) (h2 : p ∣ f (i+2))
    (hd : v ∣ f i) (hlo : f i < p*f (i+1)) :
    ∃ j, v ∣ f j ∧ f j < f (i+1) := by
  have hi : 0 < i := by
    by_contra! c
    rw [show i=0 by omega,firstOne hf] at h0
    exact hp.not_dvd_one h0
  have hn : ¬p ∣ f (i-1) := by
    intro H
    have bad := noFour hf.1 hp H
    rw [show i-1+1=i by omega,show i-1+2=i+1 by omega,show i-1+3=i+2 by omega] at bad
    exact bad h0 (by rw [he]; exact dvd_mul_right ..) h2
  obtain ⟨w,ew,_,⟨j,_,ej⟩,_⟩ := dropPrime hf hi hp h0 hn
  have hs := hf.1.2.1 (i+1)
  rw [he] at hs
  have hc := (Nat.squarefree_mul_iff.mp hs).1.symm
  rw [ew] at hd hlo
  exact ⟨j,by rw [ej]; exact hc.dvd_of_dvd_mul_left hd,
    by rw [ej]; exact Nat.lt_of_mul_lt_mul_left hlo⟩

/-- A middle occurrence with no sufficiently small preceding multiple.
It suffices to find any smaller multiple of the cofactor. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, IsLexMin f → ∀ i p v : ℕ, p.Prime →
    p ∣ f i → f (i+1) = p*v → p ∣ f (i+2) →
    (¬v ∣ f i ∨ p*f (i+1) ≤ f i) →
    ∃ j, v ∣ f j ∧ f j < f (i+1)

/-- At least two primes end their three consecutive occurrences together. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, IsLexMin f → ∀ i p v : ℕ, p.Prime →
    p ∣ f i → p ∣ f (i+1) → f (i+2) = p*v →
    (∃ r : ℕ, r.Prime ∧ r ∣ v ∧ ¬r ∣ f (i+3)) →
    ∃ j, v ∣ f j ∧ f j < f (i+2)

theorem descend (h1 : H1) (h2 : H2) (hf : IsLexMin f) (hp : p.Prime) (he : f i = p*v) :
    ∃ j, v ∣ f j ∧ f j < f i := by
  have hd : p ∣ f i := by rw [he]; exact dvd_mul_right ..
  have hv : v < f i := by
    have h := hf.1.2.1 i
    rw [he] at h ⊢
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero h.of_mul_right.ne_zero) hp.one_lt
  have easy (h : ∃ j, f j = v) : ∃ j, v ∣ f j ∧ f j < f i := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,by rw [hj],by rwa [hj]⟩
  cases i with
  | zero => rw [firstOne hf] at hd; exact (hp.not_dvd_one hd).elim
  | succ k =>
    by_cases prev : p ∣ f k
    · by_cases nxt : p ∣ f (k+2)
      · by_cases h : ¬v ∣ f k ∨ p*f (k+1) ≤ f k
        · exact h1 f hf k p v hp prev he nxt h
        push Not at h
        exact fromPrev hf hp prev he nxt h.1 h.2
      by_cases ex : ∃ r : ℕ, r.Prime ∧ r ∣ v ∧ ¬r ∣ f (k+2)
      · cases k with
        | zero => rw [firstOne hf] at prev; exact (hp.not_dvd_one prev).elim
        | succ l =>
          have hl : p ∣ f l := by
            by_contra hn
            exact nxt (hf.1.2.2 p hp (l+1) prev (.inr hn)).2.1
          exact h2 f hf l p v hp hl prev he ex
      push Not at ex
      exact easy (endAlone hf hp he nxt ex)
    obtain ⟨w,ew,_,⟨j,_,ej⟩,_⟩ := dropPrime hf (by omega : 0 < k+1) hp hd prev
    have eq : w = v := Nat.mul_left_cancel hp.pos (ew.symm.trans he)
    exact easy ⟨j,ej.trans eq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338441.main := by
  intro h1 h2 f hf
  ext d
  constructor
  · rintro ⟨i,rfl⟩
    exact hf.1.2.1 i
  intro hs
  obtain ⟨k,_,hk⟩ := multiples hf hs 0
  have ex : ∃ x, x ∈ Set.range f ∧ d ∣ x := ⟨f k,⟨k,rfl⟩,hk⟩
  classical
  obtain ⟨⟨i,hi⟩,hd⟩ := Nat.find_spec ex
  rw [← hi] at hd
  obtain ⟨a,ha⟩ := hd
  by_cases h : a = 1
  · exact ⟨i,by rw [ha,h,mul_one]⟩
  obtain ⟨p,hp,b,hb⟩ := Nat.exists_prime_and_dvd h
  have eq : f i = p * (d*b) := by rw [ha,hb,mul_left_comm]
  obtain ⟨j,hj,hlt⟩ := descend h1 h2 hf hp eq
  rw [hi] at hlt
  exact (not_le_of_gt hlt (Nat.find_min' ex ⟨⟨j,rfl⟩,dvd_trans (dvd_mul_right d b) hj⟩)).elim

end OMA.R_oeis_a338441_R2
