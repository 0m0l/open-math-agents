import OMAStatements.S_oeis_a329574

-- Reduction oeis-a329574.R1 of A329574: For every n >= 0, exactly 10 sums are prime among a(n+i) + a(n+j), 0 <= i < j < 7; lexicographically earliest such sequence of dis
-- Credit: @minimumnz
/-!
A valid finite prefix whose last seven entries have pair sums greater
than five has an infinite continuation assuming a prime tuple hypothesis.
When the window advances, copy the departing vertex's prime adjacency
pattern on the six retained terms. Positive shifts are admissible modulo
30 because the old prime sums exceed five. Chinese remaindering forces
the remaining sums to be composite without spoiling admissibility.
A diagonal limit of the growing prefixes gives the continuation.

Thus global lexicographic minimality forces eventual greedy minimization
using just the current window. It remains to prove a recurrence property
of this ordinary greedy rule, and a Dickson-type statement for at most
six translates in one arithmetic progression.
-/

namespace OMA.R_oeis_a329574_R1

open OMA.S_oeis_a329574 Finset Filter

def H1 : Prop := ∀ (s : Finset ℕ), s.card ≤ 6 →
  ∀ M b : ℕ, 0 < M → 30 ∣ M → (∀ x ∈ s, Nat.Coprime M (b+x)) →
  ∀ B : ℕ, ∃ y : ℕ, B < y ∧ y ≡ b [MOD M] ∧ ∀ x ∈ s, (y+x).Prime


/-- Recurrence for the ordinary greedy rule, with arbitrary finite initialization. -/
def H2 : Prop :=
  let fits := fun (a : ℕ → ℕ) (n m : ℕ) =>
    let b := Function.update a (n+6) m
    ((univ : Finset (Fin 7 × Fin 7)).filter
      fun q => q.1 < q.2 ∧ (b (n + q.1) + b (n + q.2)).Prime).card = 10
  ∀ a : ℕ → ℕ, Good a →
    (∀ᶠ n in atTop, ∀ m, (∀ i, i < n+6 → a i ≠ m) → fits a n m → a (n+6) ≤ m) →
    ∀ m N : ℕ, ∃ n ≥ N, fits a n m

lemma exactPattern (h : H1) (s t : Finset ℕ) (hs : s.card ≤ 6) (hd : Disjoint s t)
    (M b : ℕ) (hm : 0 < M) (h₃ : 30 ∣ M)
    (hc : ∀ x ∈ s, Nat.Coprime M (b+x)) (B : ℕ) :
    ∃ y : ℕ, B < y ∧ y ≡ b [MOD M] ∧
      (∀ x ∈ s, (y+x).Prime) ∧ ∀ x ∈ t, ¬(y+x).Prime := by
  induction t using Finset.induction_on generalizing M b B with
  | empty =>
    obtain ⟨y,l,e,p⟩ := h s hs M b hm h₃ hc B
    exact ⟨y,l,e,p,by simp⟩
  | @insert x t hx ih =>
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (M+x+s.sup id+1)
    have hmp := (Nat.coprime_of_lt_prime hm.ne' (by omega : M < p) pr).symm
    obtain ⟨c,cm,cp⟩ := Nat.chineseRemainder hmp b (p-x)
    have zx : c+x ≡ 0 [MOD p] := by
      apply (cp.add_right x).trans
      rw [Nat.sub_add_cancel (by omega : x ≤ p)]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)
    have aux : ∀ z ∈ s, Nat.Coprime (M*p) (c+z) := by
      intro z hz
      apply Nat.Coprime.mul_left
      · rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,(cm.add_right z).gcd_eq]
        exact (hc z hz).symm.gcd_eq_one
      · apply pr.coprime_iff_not_dvd.mpr
        intro d
        have he := Nat.ModEq.add_left_cancel (Nat.ModEq.refl c)
          ((Nat.modEq_zero_iff_dvd.mpr d).trans zx.symm)
        have hz' : z ≤ s.sup id := le_sup (f:=id) hz
        have ez := he.eq_of_lt_of_lt (by omega) (by omega)
        exact Finset.disjoint_left.mp hd hz (by simp [ez])
    obtain ⟨y,hy,ey,py,ny⟩ := ih (Disjoint.mono_right (subset_insert _ _) hd)
      (M*p) c (Nat.mul_pos hm pr.pos) (h₃.trans (dvd_mul_right _ _)) aux (B+p)
    refine ⟨y,by omega,(ey.of_dvd (dvd_mul_right M p)).trans cm,py,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|hz'
    · have d := Nat.modEq_zero_iff_dvd.mp (((ey.of_dvd (dvd_mul_left p M)).add_right z).trans zx)
      intro hpr
      have := (hpr.dvd_iff_eq pr.ne_one).mp d
      omega
    · exact ny z hz'

lemma copyPattern (h : H1) (s : Finset ℕ) (hs : s.card ≤ 6) (b B : ℕ)
    (large : ∀ x ∈ s, 5 < b+x) :
    ∃ y : ℕ, B < y ∧ ∀ x ∈ s, ((y+x).Prime ↔ (b+x).Prime) := by
  let u := s.filter fun x => (b+x).Prime
  have hc : ∀ x ∈ u, Nat.Coprime 30 (b+x) := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    have hl := large x hx
    rw [show 30 = 2*3*5 from rfl,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
    exact ⟨⟨(Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm,
      (Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm⟩,
      (Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm⟩
  obtain ⟨y,hy,_,p,n⟩ := exactPattern h u (s \ u) ((card_filter_le _ _).trans hs)
    (by exact disjoint_left.mpr fun z hz h => (mem_sdiff.mp h).2 hz) 30 b (by decide) dvd_rfl hc B
  refine ⟨y,hy,fun x hx => ⟨fun hyx => ?_,fun hbx => p x (mem_filter.mpr ⟨hx,hbx⟩)⟩⟩
  by_contra hn
  exact n x (mem_sdiff.mpr ⟨hx,by simp [u,hn]⟩) hyx

lemma edges_eq {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i, n ≤ i → i ≤ n+6 → a i = b i) :
    (fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) a n = (fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) b n := by
  ext q
  simp only [mem_filter,mem_univ,true_and]
  rw [h _ (by omega) (by omega), h (n+q.2.val) (by omega) (by omega)]

lemma rotate {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i, i < n+7 → b i = a i)
    (copy : ∀ i, n < i → i < n+7 → ((b (n+7) + a i).Prime ↔ (a n + a i).Prime)) :
    ((fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) b (n+1)).card = ((fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) a n).card := by
  let shiftPair (q : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
    if q.1 = 0 then (q.2-1,6) else (q.1-1,q.2-1)
  
  let backPair (q : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
    if q.2 = 6 then (0,q.1+1) else (q.1+1,q.2+1)
  
  have inv : ∀ q : Fin 7 × Fin 7, q.1 < q.2 →
      (shiftPair q).1 < (shiftPair q).2 ∧ backPair (shiftPair q) = q ∧
      (backPair q).1 < (backPair q).2 ∧ shiftPair (backPair q) = q := by decide
  have tr : ∀ q : Fin 7 × Fin 7, q.1 < q.2 →
      (q ∈ (fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) a n ↔ shiftPair q ∈ (fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) b (n+1)) := by
    rintro ⟨i,j⟩ hij
    have hs := (inv (i,j) hij).1
    simp only [mem_filter,mem_univ,true_and,hs,hij]
    change i < j at hij
    have ej : n+1+(j-1:Fin 7).val = n+j.val := by
      rw [Fin.val_sub_one_of_ne_zero (by omega)]; omega
    by_cases hi : i = 0
    · subst i
      simp only [shiftPair,if_true,Fin.val_zero,Nat.add_zero,ej,show (6:Fin 7).val = 6 by rfl]
      rw [h (n+j.val) (by omega),show n+1+6=n+7 by omega, Nat.add_comm (a (n+j.val))]
      exact (copy _ (by omega) (by omega)).symm
    · have ei : n+1+(i-1:Fin 7).val = n+i.val := by
        rw [Fin.val_sub_one_of_ne_zero hi]; omega
      simp only [shiftPair,if_neg hi,ei,ej,h (n+i.val) (by omega),h (n+j.val) (by omega)]
  symm
  apply card_bij' (fun q _ => shiftPair q) (fun q _ => backPair q)
  · exact fun q hq => (tr q (mem_filter.mp hq).2.1).mp hq
  · intro q hq
    obtain ⟨_,_,hlt,e⟩ := inv q (mem_filter.mp hq).2.1
    exact (tr _ hlt).mpr (by rwa [e])
  · exact fun q hq => (inv q (mem_filter.mp hq).2.1).2.1
  · exact fun q hq => (inv q (mem_filter.mp hq).2.1).2.2.2

lemma advance (h : H1) {a : ℕ → ℕ} {n : ℕ} (v : (fun (a : ℕ → ℕ) (n : ℕ) =>
  (∀ i j, i < j → j ≤ n+6 → a i ≠ a j) ∧
  (∀ k, k ≤ n → ((fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) a k).card = 10) ∧
  (∀ i j, n ≤ i → i < j → j ≤ n+6 → 5 < a i + a j)) a n) :
    ∃ b, (fun (a : ℕ → ℕ) (n : ℕ) =>
  (∀ i j, i < j → j ≤ n+6 → a i ≠ a j) ∧
  (∀ k, k ≤ n → ((fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) a k).card = 10) ∧
  (∀ i j, n ≤ i → i < j → j ≤ n+6 → 5 < a i + a j)) b (n+1) ∧ ∀ i, i < n+7 → b i = a i := by
  obtain ⟨inj,w,big⟩ := v
  let s := (Ioc n (n+6)).image a
  have hs : s.card ≤ 6 := card_image_le.trans (by simp)
  have all : ∀ x ∈ s, 5 < a n+x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact big _ _ le_rfl (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2
  obtain ⟨y,hy,hp⟩ := copyPattern h s hs (a n) ((range (n+7)).sup a + 5) all
  let b := Function.update a (n+7) y
  have hb : b (n+7) = y := Function.update_self _ _ _
  have old : ∀ i, i < n+7 → b i = a i := fun i hi => Function.update_of_ne hi.ne _ _
  refine ⟨b,⟨?_,?_,?_⟩,old⟩
  · intro i j hij hj
    rw [old i (by omega)]
    rcases lt_or_eq_of_le (show j ≤ n+7 by omega) with lt|eq
    · rw [old j lt]
      exact inj i j hij (by omega)
    · rw [eq,hb]
      have : a i ≤ (range (n+7)).sup a := le_sup (f:=a) (mem_range.mpr (by omega))
      omega
  · intro k hk
    rcases lt_or_eq_of_le hk with lt|rfl
    · rw [edges_eq (b:=a) (fun i _ hi => old i (by omega))]
      exact w k (by omega)
    · rw [rotate old (fun i hi hj => by
        rw [hb]
        exact hp _ (mem_image.mpr ⟨i,mem_Ioc.mpr ⟨hi,by omega⟩,rfl⟩))]
      exact w n le_rfl
  · intro i j hi hij hj
    rw [old i (by omega)]
    rcases lt_or_eq_of_le (show j ≤ n+7 by omega) with lt|eq
    · rw [old j lt]
      exact big i j (by omega) hij (by omega)
    · rw [eq,hb]; omega

lemma extend (h : H1) {a : ℕ → ℕ} {n : ℕ} (v : (fun (a : ℕ → ℕ) (n : ℕ) =>
  (∀ i j, i < j → j ≤ n+6 → a i ≠ a j) ∧
  (∀ k, k ≤ n → ((fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) a k).card = 10) ∧
  (∀ i j, n ≤ i → i < j → j ≤ n+6 → 5 < a i + a j)) a n) :
    ∃ b, Good b ∧ ∀ i, i ≤ n+6 → b i = a i := by
  let V := fun k : ℕ => {f : ℕ → ℕ // (fun (a : ℕ → ℕ) (n : ℕ) =>
  (∀ i j, i < j → j ≤ n+6 → a i ≠ a j) ∧
  (∀ k, k ≤ n → ((fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) a k).card = 10) ∧
  (∀ i j, n ≤ i → i < j → j ≤ n+6 → 5 < a i + a j)) f (n+k)}
  have step : ∀ k, ∀ f : V k, ∃ g : V (k+1), ∀ i, i ≤ n+k+6 → g.val i = f.val i := by
    intro k f
    obtain ⟨g,hg,e⟩ := advance h f.property
    exact ⟨⟨g,hg⟩,fun i hi => e i (by omega)⟩
  choose nextF he using step
  let F : ∀ k, V k := Nat.rec (motive:=V) ⟨a,v⟩ nextF
  have stable (k l : ℕ) (hkl : k ≤ l) (i : ℕ) (hi : i ≤ n+k+6) :
      (F l).val i = (F k).val i := by
    induction l, hkl using Nat.le_induction with
    | base => rfl
    | succ l hl ih => exact (he l (F l) i (by omega)).trans ih
  let b := fun i => (F i).val i
  have agree (k i : ℕ) (hi : i ≤ n+k+6) : b i = (F k).val i := by
    rcases le_total k i with hk|hk
    · exact stable k i hk i hi
    · exact (stable i k hk i (by omega)).symm
  refine ⟨b,⟨?_,?_⟩,fun i hi => agree 0 i hi⟩
  · intro i j e
    rw [agree (i+j) i (by omega),agree (i+j) j (by omega)] at e
    have hu := (F (i+j)).property.1
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (hu _ _ lt (by omega) e).elim
    · exact eq
    · exact (hu _ _ gt (by omega) e.symm).elim
  · intro k
    change ((fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) b k).card = 10
    rw [edges_eq (b:=(F k).val) (fun i _ hi => agree _ _ (by omega))]
    exact (F k).property.2.1 k (by omega)

lemma eventualMinimum (h : H1) {a : ℕ → ℕ} (ea : IsEarliest a) :
    ∀ᶠ n in atTop, (fun (a : ℕ → ℕ) (n : ℕ) =>
  ∀ m, (∀ i, i < n+6 → a i ≠ m) → (fun (a : ℕ → ℕ) (n m : ℕ) =>
  ((fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) (Function.update a (n+6) m) n).card = 10) a n m → a (n+6) ≤ m) a n := by
  have lim : Tendsto a atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using ea.1.1.tendsto_cofinite
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (eventually_gt_atTop 5))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro m fresh ok
  by_contra! lt
  let f := Function.update a (n+6) m
  have old : ∀ i, i < n+6 → f i = a i := fun i hi => Function.update_of_ne hi.ne _ _
  have last : f (n+6) = m := Function.update_self _ _ _
  have v : (fun (a : ℕ → ℕ) (n : ℕ) =>
  (∀ i j, i < j → j ≤ n+6 → a i ≠ a j) ∧
  (∀ k, k ≤ n → ((fun (a : ℕ → ℕ) (n : ℕ) => (univ : Finset (Fin 7 × Fin 7)).filter fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime) a k).card = 10) ∧
  (∀ i j, n ≤ i → i < j → j ≤ n+6 → 5 < a i + a j)) f n := by
    refine ⟨?_,?_,?_⟩
    · intro i j ij hj
      rw [old i (by omega)]
      rcases lt_or_eq_of_le hj with he|rfl
      · rw [old j he]
        exact ea.1.1.ne ij.ne
      · rw [last]; exact fresh i ij
    · intro k hk
      rcases lt_or_eq_of_le hk with he|rfl
      · rw [edges_eq (b:=a) (fun i _ hi => old i (by omega))]
        exact ea.1.2 k
      · exact ok
    · intro i j hi ij hj
      rw [old i (by omega)]
      exact lt_of_lt_of_le (hN i (by omega)) (Nat.le_add_right _ _)
  obtain ⟨b,good,init⟩ := extend h v
  exact ea.2 b good ⟨n+6,fun i hi => (init i hi.le).trans (old i hi),
    by rw [init _ le_rfl,last]; exact lt⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329574.main := by
  intro h₁ h₂ a ha m
  by_contra bad
  have hg := eventualMinimum h₁ ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 hg
  have lim : Tendsto a atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using ha.1.1.tendsto_cofinite
  obtain ⟨M,hM⟩ := eventually_atTop.1 (lim.eventually (eventually_gt_atTop m))
  obtain ⟨n,hn,ok⟩ := h₂ a ha.1 hg m (N+M)
  exact (hM (n+6) (by omega)).not_ge (hN n (by omega) m (fun i _ he => bad ⟨i,he⟩) ok)

end OMA.R_oeis_a329574_R1
