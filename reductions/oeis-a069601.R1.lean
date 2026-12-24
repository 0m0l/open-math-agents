import OMAStatements.S_oeis_a069601

/-!
# A069601. A uniform construction and a finite reduction
Credit to Cameron-Lyons (Codex).

This proves existence at all n ≥ 10^15 by a sparse square with moving
decimal positions. The prefix through 2500 is also proved here.
For the derivation and checks see LeftToSolve notes 2961871, 2961873
and 2961875. The starting idea of using a sparse A is from @csjune.
The step from an exact witness to the least containing triangular
also appears in @LDJAI's work.

Theorem lowerTail uses four choices of coefficients, one per leading
digit sector and lattice type, doubled for the two length parities.
Sort all pair sums of the reference exponents. In that order the signed
coefficients of 2 A² + 3 A give long runs of known digits after division
by nine. Each step inserts a run and a fixed five-digit word. Lemma
pipeline verifies the ordered pairs, run coefficients and corrections.

In weighted the inventory is written using its ten prefix coordinates.
The columns of W lift their multiples by 180000 to exponents of A.
A second matrix R corrects remainders in the image lattice. Each gap
of consecutive pair sums is a linear form in these coordinates.
Lemmas room and wideGap assign separate signed prices to each form.
Bounds on decimal columns keep every gap at least five after rounding,
so this same order works throughout each sector.
-/

namespace OMA.R_oeis_a069601_R1
open OMA.S_oeis_a069601

namespace DigitCone

lemma pushDigits (u : ℕ) (hu : 0 < u) (w : List ℕ) (hw : ∀ t ∈ w, t < 10) :
    ∃ v : ℕ, 0 < v ∧ Nat.digits 10 v = w ++ Nat.digits 10 u ∧
      (v : ℤ) = (Nat.ofDigits 10 w : ℕ) + (10 : ℤ)^w.length * u := by
  induction w with
  | nil => exact ⟨u, hu, rfl, by simp⟩
  | cons t l ih =>
    obtain ⟨v, hv, dv, ev⟩ := ih (fun i hi => hw i (List.mem_cons_of_mem t hi))
    refine ⟨t + 10*v, by omega, ?_, ?_⟩
    · rw [Nat.digits_add 10 (by decide) t v (hw t (by simp)) (.inr hv.ne'), dv]
      rfl
    · rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [ev]
      ring

lemma runDigits (u : ℕ) (hu : 0 < u) (d g : ℕ) (hd : d < 10) :
    ∃ v : ℕ, 0 < v ∧ Nat.digits 10 v = List.replicate g d ++ Nat.digits 10 u ∧
      9*(v:ℤ)+d = (9*(u:ℤ)+d) * (10:ℤ)^g := by
  induction g with
  | zero => exact ⟨u, hu, by simp, by simp⟩
  | succ g ih =>
    obtain ⟨v, hv, dv, ev⟩ := ih
    refine ⟨d + 10*v, by omega, ?_, ?_⟩
    · rw [Nat.digits_add 10 (by decide) d v hd (.inr hv.ne'), dv, List.replicate_succ]
      rfl
    · rw [pow_succ]
      push_cast
      linear_combination 10*ev

lemma walkStep (u d d' s t : ℕ) (c : ℤ) (w : List ℕ)
    (hu : 0 < u) (hd : d < 10) (hg : t + 5 ≤ s) (hw : w.length = 5)
    (hdig : ∀ i ∈ w, i < 10)
    (hc : 9*(Nat.ofDigits 10 w : ℕ) + (d':ℤ) = d*100000 + c) :
    ∃ v : ℕ, 0 < v ∧
      (9*(v:ℤ)+d') * 10^t = (9*(u:ℤ)+d) * 10^s + c*10^t ∧
      ∀ i : ℕ, ((Nat.digits 10 v).count i:ℤ) = ((Nat.digits 10 u).count i:ℤ) +
        ((w.count i:ℤ) - (if d=i then 5 else 0)) + (if d=i then (s:ℤ)-t else 0) := by
  obtain ⟨r, hr, dr, er⟩ := runDigits u hu d (s-t-5) hd
  obtain ⟨v, hv, dv, ev⟩ := pushDigits r hr w hdig
  refine ⟨v, hv, ?_, ?_⟩
  · rw [hw] at ev
    have ht : (10:ℤ)^s = 10^(s-t-5) * 10^5 * 10^t := by
      rw [← pow_add, ← pow_add, show s-t-5+5+t=s by omega]
    rw [ht, ev]
    linear_combination 10^t * hc + 100000 * 10^t * er
  · intro i
    rw [dv, dr, List.count_append, List.count_append, List.count_replicate]
    by_cases h : d=i
    · simp [h]; omega
    · simp [h]; omega

/- The edge from one pair to the next records both carry digits and
the five fixed low digits of the intervening decimal block. -/
lemma walk (X : ℕ × ℕ → ℕ) (Q : ℕ × ℕ → ℤ) (hzero : X (0,0) = 0)
    (T : List (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) × List ℕ))
    (u : ℕ) (s : (ℕ × ℕ) × ℕ) (hu : 0 < u)
    (hpath : T.map Prod.fst ++ [((0,0),0)] = s :: T.map (fun t => t.2.1))
    (hedges : ∀ t ∈ T, t.1.2 < 10 ∧ t.2.2.length=5 ∧ (∀ d ∈ t.2.2, d<10) ∧
      9 * (Nat.ofDigits 10 t.2.2:ℕ) + (t.2.1.2:ℤ) = t.1.2 * 100000 + Q t.2.1.1 ∧
      X t.2.1.1 + 5 ≤ X t.1.1) :
    ∃ v : ℕ, 0 < v ∧
      9*(v:ℤ) = (9*(u:ℤ)+s.2)*10^(X s.1) +
        (T.map fun t => Q t.2.1.1 * 10^(X t.2.1.1)).sum ∧
      ∀ i : ℕ, ((Nat.digits 10 v).count i : ℤ) = ((Nat.digits 10 u).count i : ℤ) +
        (T.map fun t => (t.2.2.count i:ℤ) - (if t.1.2=i then 5 else 0)).sum +
        (T.map fun t => if t.1.2=i then (X t.1.1:ℤ)-X t.2.1.1 else 0).sum := by
  induction T generalizing u s with
  | nil =>
    have he : ((0,0),0) = s := by simpa using hpath
    subst s
    exact ⟨u,hu, by simp [hzero], by simp⟩
  | cons a T ih =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hpath
    obtain ⟨rfl, hp⟩ := hpath
    obtain ⟨⟨hd,hw,hdig,hc,hg⟩,hrest⟩ := List.forall_mem_cons.mp hedges
    obtain ⟨r,hr,er,dr⟩ := walkStep u _ _ _ _ _ _ hu hd hg hw hdig hc
    obtain ⟨v,hv,ev,dv⟩ := ih r a.2.1 hr hp hrest
    refine ⟨v,hv,?_,?_⟩
    · rw [ev,er,List.map_cons,List.sum_cons]
      ring
    · intro i
      simp only [dv, dr, List.map_cons, List.sum_cons]
      ring

lemma rowCalc (n : ℕ) (F : ℕ → ℤ) :
    ((List.range (n+1)).map (fun j =>
      (if n=j then (2:ℤ) else 4) * F n * F j + if j=0 then 3 * F n else 0)).sum =
    4 * F n * ((List.range n).map F).sum + 2 * (F n)^2 + 3 * F n := by
  rw [List.sum_map_add]
  have h : ((List.range (n+1)).map (fun j => if j=0 then 3*F n else 0)).sum = 3*F n := by
    rw [List.sum_range_succ']
    simp
  rw [h, List.sum_range_succ]
  have h1 : ((List.range n).map (fun j => (if n=j then (2:ℤ) else 4)*F n*F j)).sum =
      ((List.range n).map (fun j => 4*F n*F j)).sum := by
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [if_neg (List.mem_range.mp hj).ne']
  rw [h1, if_pos rfl]
  have aux (l : List ℕ) : (l.map (fun j => 4*F n*F j)).sum = 4*F n*(l.map F).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  rw [aux]
  ring

lemma sumPairs (F : ℕ → ℤ) (n : ℕ) :
    (((List.range n).flatMap (fun i => (List.range (i+1)).map (Prod.mk i))).map (fun p =>
      (if p.1=p.2 then (2:ℤ) else 4) * F p.1 * F p.2 + if p.2=0 then 3 * F p.1 else 0)).sum =
    2 * ((List.range n).map F).sum ^ 2 + 3 * ((List.range n).map F).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
    simp only [List.flatMap_singleton, List.map_map, Function.comp_def]
    rw [rowCalc, List.map_append]
    simp only [List.map_singleton, List.sum_append, List.sum_singleton]
    ring

lemma triangular_of_square (v : ℕ) (A : ℤ)
    (hv : 9*(v:ℤ) = 2*A^2 + 3*A) : IsTriangular v := by
  have hA : 3 ∣ A := by
    have hs : 3 ∣ A^2 := by omega
    exact (Int.prime_three.dvd_of_dvd_pow hs)
  obtain ⟨k,hk⟩ := hA
  have h : (2*(v:ℤ)) = 2*k*(2*k+1) := by
    rw [hk] at hv
    nlinarith only [hv]
  obtain ⟨b,hb⟩ : ∃ b : ℕ, 2*(v:ℤ) = (b:ℤ)*(b+1) := by
    by_cases hp : 0 ≤ 2*k
    · exact ⟨(2*k).toNat, by rw [Int.toNat_of_nonneg hp, h]⟩
    · refine ⟨(-2*k-1).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), h]
      ring
  have hn : 2*v=b*(b+1) := by exact_mod_cast hb
  exact ⟨b, by omega⟩

lemma triangular_of_pairs (n : ℕ) (a : List ℤ) (x : ℕ → ℕ) (hx : x 0 = 0)
    (P : List (ℕ × ℕ))
    (hp : P.Perm ((List.range n).flatMap (fun i => (List.range (i+1)).map (Prod.mk i))))
    (v : ℕ) (hv : 9*(v:ℤ) = (P.map fun p =>
      ((if p.1=p.2 then (2:ℤ) else 4) * a.getD p.1 0 * a.getD p.2 0 +
        if p.2=0 then 3*a.getD p.1 0 else 0) * 10^(x p.1+x p.2)).sum) : IsTriangular v := by
  let F (j : ℕ) := a.getD j 0 * 10^(x j)
  apply triangular_of_square v ((List.range n).map F).sum
  rw [hv, ← sumPairs F n, ← (hp.map _).sum_eq]
  congr 1
  apply List.map_congr_left
  intro p _
  dsimp [F]
  rw [pow_add]
  by_cases ht : p.2=0
  · rw [if_pos ht, if_pos ht, ht, hx, pow_zero]; ring
  · rw [if_neg ht, if_neg ht]; ring

lemma realizeX (G : (ℕ → ℤ) → (ℕ → ℤ) → Prop) (K : ℕ) (hK : 0 < K) (W R : List (List ℤ)) (q p : ℕ → ℤ)
    (hs : W.length=K ∧ R.length=K)
    (hmat : ∀ i ∈ List.range K,
      if i=0 then ∀ j ∈ List.range 10, (W.getD i []).getD j 0 = 0 ∧ (R.getD i []).getD j 0 = 0
      else G ((W.getD i []).getD · 0) ((R.getD i []).getD · 0))
    (hgap : (∀ w r : ℕ → ℤ, G w r →
        5 ≤ ∑ j ∈ Finset.range 10, (w j * q j + r j * p j))) :
    ∃ x : ℕ → ℕ, x 0 = 0 ∧ ∀ i : ℕ, (x i:ℤ) =
      ∑ j ∈ Finset.range 10, ((W.getD i []).getD j 0 * q j + (R.getD i []).getD j 0 * p j) := by
  let v := fun (i : ℕ) => ∑ j ∈ Finset.range 10,
    ((W.getD i []).getD j 0 * q j + (R.getD i []).getD j 0 * p j)
  have h0 : v 0 = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h := hmat 0 (by simpa using hK)
    rw [if_pos rfl] at h
    specialize h j (List.mem_range.mpr (Finset.mem_range.mp hj))
    simp only [h.1,h.2,zero_mul,add_zero]
  refine ⟨fun i => (v i).toNat, by simp [h0], ?_⟩
  intro i
  change ((v i).toNat:ℤ) = v i
  apply Int.toNat_of_nonneg
  by_cases hi : i<K
  · by_cases hn : i=0
    · simp [hn,h0]
    have hc : 5 ≤ v i := by
      apply hgap ((W.getD i []).getD · 0) ((R.getD i []).getD · 0)
      simpa only [if_neg hn] using hmat i (List.mem_range.mpr hi)
    exact le_trans (by decide : (0:ℤ) ≤ 5) hc
  · have hw : W.length ≤ i := by omega
    have hr : R.length ≤ i := by omega
    simp [v, List.getD_eq_getElem?_getD, List.getElem?_eq_none hw, List.getElem?_eq_none hr]

lemma gapEq (W R : ℕ → ℕ → ℤ) (q p : ℕ → ℤ) (x : ℕ → ℕ)
    (hx : ∀ i, (x i:ℤ) = ∑ j ∈ Finset.range 10, (W i j * q j + R i j * p j))
    (a b : ℕ × ℕ) :
    ((x a.1+x a.2:ℕ):ℤ) - (x b.1+x b.2:ℕ) =
      ∑ j ∈ Finset.range 10, ((W a.1 j + W a.2 j - (W b.1 j + W b.2 j)) * q j +
         (R a.1 j + R a.2 j - (R b.1 j + R b.2 j)) * p j) := by
  simp only [Nat.cast_add, hx, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma runSum (W R : ℕ → ℕ → ℤ) (q p : ℕ → ℤ) (x : ℕ → ℕ)
    (hx : ∀ i, (x i:ℤ) = ∑ j ∈ Finset.range 10, (W i j * q j + R i j * p j))
    (T : List (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) × List ℕ)) (d : ℕ) :
    let X := fun (a : ℕ × ℕ) => x a.1 + x a.2
    let add := fun (U : ℕ → ℕ → ℤ) (i : ℕ × ℕ) j => U i.1 j + U i.2 j
    let F := fun U j => (T.map fun t => if t.1.2 = d then add U t.1.1 j - add U t.2.1.1 j else (0:ℤ)).sum
    (T.map fun t => if t.1.2=d then (X t.1.1:ℤ) - X t.2.1.1 else 0).sum =
      ∑ j ∈ Finset.range 10, (F W j * q j + F R j * p j) := by
  dsimp only
  induction T with
  | nil => simp
  | cons a T ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases ha : a.1.2=d
    · simp only [if_pos ha, gapEq W R q p x hx, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp [ha]

set_option maxHeartbeats 2400000 in
lemma pipeline (K z : ℕ) (m : ℤ) (G : (ℕ → ℤ) → (ℕ → ℤ) → Prop) (a b : List ℤ)
    (W R : List (List ℤ)) (u : ℕ)
    (T : List (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) × List ℕ))
    (hcheck :
      let entries := fun (U : List (List ℤ)) i j => (U.getD i []).getD j 0
      let add := fun U (i : ℕ × ℕ) j => entries U i.1 j + entries U i.2 j
      let Q := fun (i : ℕ × ℕ) => (if i.1=i.2 then (2:ℤ) else 4) * a.getD i.1 0 * a.getD i.2 0 + if i.2=0 then 3*a.getD i.1 0 else 0
      let F := fun U d j => (T.map fun t => if t.1.2 = d then add U t.1.1 j - add U t.2.1.1 j else (0:ℤ)).sum
      (0 < K ∧ 0 < u ∧ 9*(u:ℤ)+z=Q (K-1,K-1)) ∧
      (W.length=K ∧ R.length=K) ∧
      (∀ i ∈ List.range K,
        if i=0 then ∀ j ∈ List.range 10, entries W i j = 0 ∧ entries R i j = 0
        else G (entries W i) (entries R i)) ∧
      (T.map Prod.fst ++ [((0,0),0)]=[((K-1,K-1),z)] ++ T.map (fun t => t.2.1)) ∧
      (T.map (fun t => t.2.1.1) |>.cons (K-1,K-1)).Perm ((List.range K).flatMap fun i => (List.range (i+1)).map (Prod.mk i)) ∧
      (∀ t ∈ T, t.1.2 < 10 ∧ t.2.2.length=5 ∧ (∀ d ∈ t.2.2, d<10) ∧
        9 * (Nat.ofDigits 10 t.2.2:ℕ) + (t.2.1.2:ℤ) = t.1.2 * 100000 + Q t.2.1.1 ∧
        G (fun j => add W t.1.1 j - add W t.2.1.1 j)
          (fun j => add R t.1.1 j - add R t.2.1.1 j)) ∧
      (∀ d ∈ List.range 10, ((Nat.digits 10 u).count d:ℤ)+(T.map (fun t => (t.2.2.count d:ℤ) - (if t.1.2=d then 5 else 0))).sum = b.getD d 0 ∧
        ∀ j ∈ List.range 10,
        F W d j = (if j=0 then 180000 else (if 0<d ∧ d≤j then 180000 else 0)) ∧
        F R d j = (if j=0 then if d=0 then 2 else 0 else if j=1 then (if d=0 then -m else if d=1 then m else 0) else if d=0 then (j:ℤ)-1 else if d=1 then -(j:ℤ) else if d=j then 1 else 0))) :
    ∀ q p : ℕ → ℤ, (∀ w r : ℕ → ℤ, G w r →
        5 ≤ ∑ j ∈ Finset.range 10, (w j * q j + r j * p j)) →
      ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 → ((Nat.digits 10 v).count d : ℤ) =
        b.getD d 0 + ∑ j ∈ Finset.range 10, (
          (if j=0 then 180000 else (if 0<d ∧ d≤j then 180000 else 0))*q j +
          (if j=0 then if d=0 then 2 else 0 else if j=1 then (if d=0 then -m else if d=1 then m else 0) else if d=0 then (j:ℤ)-1 else if d=1 then -(j:ℤ) else if d=j then 1 else 0)*p j) := by
  intro q p hgap
  let entries := fun (U : List (List ℤ)) i j => (U.getD i []).getD j 0
  let add := fun U (i : ℕ × ℕ) j => entries U i.1 j + entries U i.2 j
  let Q := fun (i : ℕ × ℕ) => (if i.1=i.2 then (2:ℤ) else 4) * a.getD i.1 0 * a.getD i.2 0 + if i.2=0 then 3*a.getD i.1 0 else 0
  obtain ⟨⟨hK,hu,hbase⟩,hsize,hrows,hpath,hperm,hedges,hcount⟩ := hcheck
  obtain ⟨x,hzero,hx⟩ := realizeX G K hK W R q p hsize hrows hgap
  let X := fun (a : ℕ × ℕ) => x a.1 + x a.2
  have hc : ∀ t ∈ T, t.1.2 < 10 ∧ t.2.2.length=5 ∧ (∀ d ∈ t.2.2, d<10) ∧
      9 * (Nat.ofDigits 10 t.2.2:ℕ) + (t.2.1.2:ℤ) = t.1.2 * 100000 + Q t.2.1.1 ∧
      X t.2.1.1 + 5 ≤ X t.1.1 := by
    intro t ht
    obtain ⟨h1,h2,h3,h4,h5⟩ := hedges t ht
    refine ⟨h1,h2,h3,h4,?_⟩
    have hw := hgap (fun j => add W t.1.1 j - add W t.2.1.1 j)
      (fun j => add R t.1.1 j - add R t.2.1.1 j) h5
    have hg : 5 ≤ (X t.1.1:ℤ) - X t.2.1.1 := by
      exact (gapEq (entries W) (entries R) q p x hx t.1.1 t.2.1.1).symm ▸ hw
    omega
  obtain ⟨v,_,hv,hd⟩ := walk X Q (by simp [X,hzero]) T u ((K-1,K-1),z) hu hpath hc
  refine ⟨v, triangular_of_pairs K a x hzero _ hperm v ?_, ?_⟩
  · change 9*(v:ℤ) = (9*(u:ℤ)+z)*10^(X (K-1,K-1)) +
      (T.map fun t => Q t.2.1.1 * 10^(X t.2.1.1)).sum at hv
    rw [hbase] at hv
    rw [List.map_cons, List.sum_cons, List.map_map]
    exact hv
  · intro d h
    obtain ⟨hb,hf⟩ := hcount d (List.mem_range.mpr h)
    rw [hd d,hb]
    apply congrArg (b.getD d 0 + ·)
    refine (runSum (entries W) (entries R) q p x hx T d).trans ?_
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨h1,h2⟩ := hf j (List.mem_range.mpr (Finset.mem_range.mp hj))
    exact congrArg₂ (· + ·) (congrArg (· * q j) h1) (congrArg (· * p j) h2)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma stored030 :
    let b : List ℤ := [16,0,-11,-3,-6,-4,-5,-5,10,10]
    let lo : ℕ := 0
    let hi : ℕ := 2
    let G := fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))
    let m : ℤ := 3
    ∀ q p : ℕ → ℤ, (∀ w r : ℕ → ℤ, G w r →
        5 ≤ ∑ j ∈ Finset.range 10, (w j * q j + r j * p j)) →
      ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 → ((Nat.digits 10 v).count d : ℤ) =
        b.getD d 0 + ∑ j ∈ Finset.range 10, (
          (if j=0 then 180000 else (if 0<d ∧ d≤j then 180000 else 0))*q j +
          (if j=0 then if d=0 then 2 else 0 else if j=1 then (if d=0 then -m else if d=1 then m else 0) else if d=0 then (j:ℤ)-1 else if d=1 then -(j:ℤ) else if d=j then 1 else 0)*p j) := by
  refine pipeline 15 9 3
    (let lo : ℕ := 0
     let hi : ℕ := 2
     fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))) [-9,8,-2,2,-5,4,8,4,7,-8,-5,-6,-6,-4,15] [16,0,-11,-3,-6,-4,-5,-5,10,10]
    [[0,0,0,0,0,0,0,0,0,0],
     [48362,-555,-15574,-11196,11622,2154,16946,48864,57069,30659],
     [51934,-5720,3815,18940,39369,24911,35351,55572,82847,39056],
     [162435,5921,20398,40938,50729,45540,78754,69379,115020,91889],
     [294739,12516,34403,56468,83278,109657,147035,183965,209788,241858],
     [311357,12951,45946,50255,103446,108628,147636,159522,238857,233261],
     [405409,24187,59753,89799,151937,163599,221355,243400,302974,336509],
     [460466,36307,71524,107163,156229,212820,274126,291347,362820,383439],
     [557894,40572,95958,157824,226412,284562,332150,352042,431012,494288],
     [579364,40565,107275,150415,203014,248291,328501,396287,444257,509061],
     [680606,65666,140859,199247,281350,327451,403141,458879,537572,592912],
     [683998,58260,134458,197237,279923,334102,390896,450811,546545,581686],
     [763365,57443,144655,212278,305052,407765,470115,535491,570127,661535],
     [896780,97419,191231,272078,361511,460975,552363,639382,711158,821393],
     [900000,90000,180000,270000,360000,450000,540000,630000,720000,810000]]
    [[0,0,0,0,0,0,0,0,0,0],
     [-1,-1,2,-1,0,-2,-1,-1,2,-2],
     [2,0,4,2,3,-4,1,0,1,-2],
     [-1,-4,1,3,2,2,1,6,0,6],
     [-15,-8,-5,-14,-4,16,6,6,-3,-1],
     [1,-2,6,1,4,-4,2,1,3,-2],
     [0,-3,3,3,2,-2,-1,3,1,3],
     [-2,-5,1,4,0,0,-4,5,0,7],
     [2,-1,4,4,0,-7,-6,-2,4,1],
     [-1,-1,3,-3,1,-1,2,-1,2,-4],
     [2,-1,5,2,3,-5,0,0,1,-2],
     [11,1,9,14,7,-14,-4,1,3,4],
     [-1,-2,1,-1,0,1,0,1,2,1],
     [3,0,0,6,-3,-6,-10,-2,2,5],
     [1,0,0,0,0,0,0,0,0,0]]
    49
    [(((14,14),9),((14,13),3),[3,7,9,9,9]),(((14,13),3),((13,13),8),[6,3,3,3,3]),
     (((13,13),8),((14,12),8),[8,4,8,8,8]),(((14,12),8),((13,12),5),[9,9,8,8,8]),
     (((13,12),5),((14,11),5),[5,1,5,5,5]),(((14,11),5),((13,11),2),[6,6,5,5,5]),
     (((13,11),2),((14,10),8),[8,8,1,2,2]),(((14,10),8),((13,10),7),[7,9,8,8,8]),
     (((13,10),7),((12,12),7),[5,8,7,7,7]),(((12,12),7),((14,9),4),[4,2,7,7,7]),
     (((14,9),4),((13,9),6),[8,5,4,4,4]),(((13,9),6),((14,8),3),[3,1,7,6,6]),
     (((14,8),3),((13,8),8),[0,2,3,3,3]),(((13,8),8),((12,11),8),[4,0,9,8,8]),
     (((12,11),8),((12,10),2),[2,0,9,8,8]),(((12,10),2),((11,11),2),[0,3,2,2,2]),
     (((11,11),2),((11,10),5),[5,3,2,2,2]),(((11,10),5),((10,10),1),[1,6,5,5,5]),
     (((10,10),1),((14,7),7),[7,3,1,1,1]),(((14,7),7),((13,7),6),[0,7,7,7,7]),
     (((13,7),6),((12,9),9),[7,8,6,6,6]),(((12,9),9),((12,8),3),[1,8,9,9,9]),
     (((12,8),3),((14,6),6),[6,8,3,3,3]),(((14,6),6),((13,6),4),[2,5,6,6,6]),
     (((13,6),4),((11,9),7),[5,6,4,4,4]),(((11,9),7),((10,9),5),[5,9,7,7,7]),
     (((10,9),5),((11,8),8),[6,3,5,5,5]),(((11,8),8),((10,8),3),[3,7,8,8,8]),
     (((10,8),3),((12,7),6),[2,2,3,3,3]),(((12,7),6),((14,5),3),[3,9,6,6,6]),
     (((14,5),3),((13,5),2),[6,2,3,3,3]),(((13,5),2),((14,4),8),[8,8,1,2,2]),
     (((14,4),8),((13,4),7),[7,9,8,8,8]),(((13,4),7),((12,6),4),[6,5,7,7,7]),
     (((12,6),4),((9,9),6),[8,5,4,4,4]),(((9,9),6),((11,7),9),[5,5,6,6,6]),
     (((11,7),9),((10,7),1),[1,9,9,9,9]),(((10,7),1),((9,8),2),[6,8,0,1,1]),
     (((9,8),2),((8,8),1),[3,3,2,2,2]),(((8,8),1),((11,6),7),[9,8,0,1,1]),
     (((11,6),7),((10,6),9),[9,5,7,7,7]),(((10,6),9),((12,5),3),[9,8,9,9,9]),
     (((12,5),3),((14,3),6),[6,4,3,3,3]),(((14,3),6),((13,3),1),[3,6,6,6,6]),
     (((13,3),1),((12,4),4),[4,2,1,1,1]),(((12,4),4),((9,7),2),[0,3,4,4,4]),
     (((9,7),2),((8,7),6),[4,3,2,2,2]),(((8,7),6),((11,5),9),[5,5,6,6,6]),
     (((11,5),9),((10,5),1),[1,9,9,9,9]),(((10,5),1),((9,6),6),[2,8,0,1,1]),
     (((9,6),6),((11,4),0),[0,8,6,6,6]),(((11,4),0),((10,4),1),[1,1,0,0,0]),
     (((10,4),1),((8,6),9),[5,3,1,1,1]),(((8,6),9),((14,2),6),[6,8,9,9,9]),
     (((14,2),6),((13,2),2),[0,7,6,6,6]),(((13,2),2),((14,1),5),[5,7,2,2,2]),
     (((14,1),5),((13,1),3),[1,4,5,5,5]),(((13,1),3),((12,3),0),[8,2,3,3,3]),
     (((12,3),0),((7,7),5),[3,0,0,0,0]),(((7,7),5),((14,0),5),[0,0,5,5,5]),
     (((14,0),5),((13,0),2),[0,7,5,5,5]),(((13,0),2),((9,5),0),[8,0,2,2,2]),
     (((9,5),0),((9,4),7),[7,1,0,0,0]),(((9,4),7),((8,5),2),[0,9,7,7,7]),
     (((8,5),2),((7,6),4),[6,3,2,2,2]),(((7,6),4),((8,4),8),[8,2,4,4,4]),
     (((8,4),8),((11,3),5),[3,8,8,8,8]),(((11,3),5),((10,3),1),[1,5,5,5,5]),
     (((10,3),1),((12,2),4),[6,1,1,1,1]),(((12,2),4),((12,1),1),[3,2,4,4,4]),
     (((12,1),1),((6,6),3),[5,2,1,1,1]),(((6,6),3),((7,5),4),[0,4,3,3,3]),
     (((7,5),4),((12,0),4),[6,6,4,4,4]),(((12,0),4),((7,4),5),[5,3,4,4,4]),
     (((7,4),5),((9,3),4),[8,4,5,5,5]),(((9,3),4),((11,2),7),[9,4,4,4,4]),
     (((11,2),7),((10,2),2),[2,8,7,7,7]),(((10,2),2),((11,1),8),[0,0,2,2,2]),
     (((11,1),8),((10,1),1),[1,7,8,8,8]),(((10,1),1),((8,3),3),[7,1,1,1,1]),
     (((8,3),3),((6,5),5),[7,4,3,3,3]),(((6,5),5),((6,4),7),[7,3,5,5,5]),
     (((6,4),7),((11,0),7),[9,9,7,7,7]),(((11,0),7),((10,0),1),[6,9,7,7,7]),
     (((10,0),1),((9,2),2),[8,1,1,1,1]),(((9,2),2),((9,1),7),[3,9,1,2,2]),
     (((9,1),7),((7,3),3),[1,8,7,7,7]),(((7,3),3),((5,5),8),[6,3,3,3,3]),
     (((5,5),8),((8,2),6),[2,8,8,8,8]),(((8,2),6),((8,1),5),[1,9,6,6,6]),
     (((8,1),5),((5,4),6),[6,4,5,5,5]),(((5,4),6),((4,4),2),[2,7,6,6,6]),
     (((4,4),2),((9,0),5),[1,5,2,2,2]),(((9,0),5),((6,3),6),[2,6,5,5,5]),
     (((6,3),6),((8,0),9),[0,4,6,6,6]),(((8,0),9),((7,2),4),[6,9,9,9,9]),
     (((7,2),4),((7,1),6),[8,5,4,4,4]),(((7,1),6),((5,3),2),[0,7,6,6,6]),
     (((5,3),2),((7,0),5),[7,0,2,2,2]),(((7,0),5),((6,2),4),[8,4,5,5,5]),
     (((6,2),4),((4,3),0),[0,4,4,4,4]),(((4,3),0),((6,1),4),[8,2,0,0,0]),
     (((6,1),4),((6,0),1),[5,1,4,4,4]),(((6,0),1),((5,2),5),[7,0,1,1,1]),
     (((5,2),5),((5,1),7),[9,6,5,5,5]),(((5,1),7),((4,2),2),[2,8,7,7,7]),
     (((4,2),2),((4,1),4),[4,0,2,2,2]),(((4,1),4),((3,3),3),[5,4,4,4,4]),
     (((3,3),3),((5,0),6),[8,1,3,3,3]),(((5,0),6),((4,0),9),[4,8,6,6,6]),
     (((4,0),9),((3,2),2),[8,9,9,9,9]),(((3,2),2),((3,1),3),[9,2,2,2,2]),
     (((3,1),3),((3,0),0),[6,2,3,3,3]),(((3,0),0),((2,2),8),[0,0,0,0,0]),
     (((2,2),8),((2,1),7),[1,8,8,8,8]),(((2,1),7),((1,1),0),[2,9,7,7,7]),
     (((1,1),0),((2,0),3),[7,0,0,0,0]),(((2,0),3),((1,0),0),[4,0,3,3,3]),
     (((1,0),0),((0,0),0),[5,1,0,0,0])] ?_
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma stored031 :
    let b : List ℤ := [19,0,-10,-6,-6,-1,-7,-4,7,11]
    let lo : ℕ := 0
    let hi : ℕ := 2
    let G := fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))
    let m : ℤ := 3
    ∀ q p : ℕ → ℤ, (∀ w r : ℕ → ℤ, G w r →
        5 ≤ ∑ j ∈ Finset.range 10, (w j * q j + r j * p j)) →
      ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 → ((Nat.digits 10 v).count d : ℤ) =
        b.getD d 0 + ∑ j ∈ Finset.range 10, (
          (if j=0 then 180000 else (if 0<d ∧ d≤j then 180000 else 0))*q j +
          (if j=0 then if d=0 then 2 else 0 else if j=1 then (if d=0 then -m else if d=1 then m else 0) else if d=0 then (j:ℤ)-1 else if d=1 then -(j:ℤ) else if d=j then 1 else 0)*p j) := by
  refine pipeline 15 9 3
    (let lo : ℕ := 0
     let hi : ℕ := 2
     fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))) [-9,8,-2,2,-5,4,8,4,7,-8,-5,-6,-6,-4,51] [19,0,-10,-6,-6,-1,-7,-4,7,11]
    [[0,0,0,0,0,0,0,0,0,0],
     [48362,-555,-15574,-11196,11622,2154,16946,48864,57069,30659],
     [51934,-5720,3815,18940,39369,24911,35351,55572,82847,39056],
     [162435,5921,20398,40938,50729,45540,78754,69379,115020,91889],
     [294739,12516,34403,56468,83278,109657,147035,183965,209788,241858],
     [311357,12951,45946,50255,103446,108628,147636,159522,238857,233261],
     [405409,24187,59753,89799,151937,163599,221355,243400,302974,336509],
     [460466,36307,71524,107163,156229,212820,274126,291347,362820,383439],
     [557894,40572,95958,157824,226412,284562,332150,352042,431012,494288],
     [579364,40565,107275,150415,203014,248291,328501,396287,444257,509061],
     [680606,65666,140859,199247,281350,327451,403141,458879,537572,592912],
     [683998,58260,134458,197237,279923,334102,390896,450811,546545,581686],
     [763365,57443,144655,212278,305052,407765,470115,535491,570127,661535],
     [896780,97419,191231,272078,361511,460975,552363,639382,711158,821393],
     [900000,90000,180000,270000,360000,450000,540000,630000,720000,810000]]
    [[0,0,0,0,0,0,0,0,0,0],
     [-1,-1,2,-1,0,-2,-1,-1,2,-2],
     [2,0,4,2,3,-4,1,0,1,-2],
     [-1,-4,1,3,2,2,1,6,0,6],
     [-15,-8,-5,-14,-4,16,6,6,-3,-1],
     [1,-2,6,1,4,-4,2,1,3,-2],
     [0,-3,3,3,2,-2,-1,3,1,3],
     [-2,-5,1,4,0,0,-4,5,0,7],
     [2,-1,4,4,0,-7,-6,-2,4,1],
     [-1,-1,3,-3,1,-1,2,-1,2,-4],
     [2,-1,5,2,3,-5,0,0,1,-2],
     [11,1,9,14,7,-14,-4,1,3,4],
     [-1,-2,1,-1,0,1,0,1,2,1],
     [3,0,0,6,-3,-6,-10,-2,2,5],
     [1,0,0,0,0,0,0,0,0,0]]
    577
    [(((14,14),9),((14,13),3),[9,0,9,9,9]),(((14,13),3),((13,13),8),[6,3,3,3,3]),
     (((13,13),8),((14,12),8),[2,5,7,8,8]),(((14,12),8),((13,12),5),[9,9,8,8,8]),
     (((13,12),5),((14,11),5),[9,1,4,5,5]),(((14,11),5),((13,11),2),[6,6,5,5,5]),
     (((13,11),2),((14,10),8),[8,0,1,2,2]),(((14,10),8),((13,10),7),[7,9,8,8,8]),
     (((13,10),7),((12,12),7),[5,8,7,7,7]),(((12,12),7),((14,9),4),[6,9,5,7,7]),
     (((14,9),4),((13,9),6),[8,5,4,4,4]),(((13,9),6),((14,8),3),[5,2,8,6,6]),
     (((14,8),3),((13,8),8),[0,2,3,3,3]),(((13,8),8),((12,11),8),[4,0,9,8,8]),
     (((12,11),8),((12,10),2),[2,0,9,8,8]),(((12,10),2),((11,11),2),[0,3,2,2,2]),
     (((11,11),2),((11,10),5),[5,3,2,2,2]),(((11,10),5),((10,10),1),[1,6,5,5,5]),
     (((10,10),1),((14,7),7),[1,0,2,1,1]),(((14,7),7),((13,7),6),[0,7,7,7,7]),
     (((13,7),6),((12,9),9),[7,8,6,6,6]),(((12,9),9),((12,8),3),[1,8,9,9,9]),
     (((12,8),3),((14,6),6),[4,1,5,3,3]),(((14,6),6),((13,6),4),[2,5,6,6,6]),
     (((13,6),4),((11,9),7),[5,6,4,4,4]),(((11,9),7),((10,9),5),[5,9,7,7,7]),
     (((10,9),5),((11,8),8),[6,3,5,5,5]),(((11,8),8),((10,8),3),[3,7,8,8,8]),
     (((10,8),3),((12,7),6),[2,2,3,3,3]),(((12,7),6),((14,5),3),[7,5,7,6,6]),
     (((14,5),3),((13,5),2),[6,2,3,3,3]),(((13,5),2),((14,4),8),[8,0,1,2,2]),
     (((14,4),8),((13,4),7),[7,9,8,8,8]),(((13,4),7),((12,6),4),[6,5,7,7,7]),
     (((12,6),4),((9,9),6),[8,5,4,4,4]),(((9,9),6),((11,7),9),[5,5,6,6,6]),
     (((11,7),9),((10,7),1),[1,9,9,9,9]),(((10,7),1),((9,8),2),[6,8,0,1,1]),
     (((9,8),2),((8,8),1),[3,3,2,2,2]),(((8,8),1),((11,6),7),[9,8,0,1,1]),
     (((11,6),7),((10,6),9),[9,5,7,7,7]),(((10,6),9),((12,5),3),[9,8,9,9,9]),
     (((12,5),3),((14,3),6),[8,7,3,3,3]),(((14,3),6),((13,3),1),[3,6,6,6,6]),
     (((13,3),1),((12,4),4),[4,2,1,1,1]),(((12,4),4),((9,7),2),[0,3,4,4,4]),
     (((9,7),2),((8,7),6),[4,3,2,2,2]),(((8,7),6),((11,5),9),[5,5,6,6,6]),
     (((11,5),9),((10,5),1),[1,9,9,9,9]),(((10,5),1),((9,6),6),[2,8,0,1,1]),
     (((9,6),6),((11,4),0),[0,8,6,6,6]),(((11,4),0),((10,4),1),[1,1,0,0,0]),
     (((10,4),1),((8,6),9),[5,3,1,1,1]),(((8,6),9),((14,2),6),[4,5,9,9,9]),
     (((14,2),6),((13,2),2),[0,7,6,6,6]),(((13,2),2),((14,1),5),[3,0,4,2,2]),
     (((14,1),5),((13,1),3),[1,4,5,5,5]),(((13,1),3),((12,3),0),[8,2,3,3,3]),
     (((12,3),0),((7,7),5),[3,0,0,0,0]),(((7,7),5),((14,0),5),[8,6,3,5,5]),
     (((14,0),5),((13,0),2),[0,7,5,5,5]),(((13,0),2),((9,5),0),[8,0,2,2,2]),
     (((9,5),0),((9,4),7),[7,1,0,0,0]),(((9,4),7),((8,5),2),[0,9,7,7,7]),
     (((8,5),2),((7,6),4),[6,3,2,2,2]),(((7,6),4),((8,4),8),[8,2,4,4,4]),
     (((8,4),8),((11,3),5),[3,8,8,8,8]),(((11,3),5),((10,3),1),[1,5,5,5,5]),
     (((10,3),1),((12,2),4),[6,1,1,1,1]),(((12,2),4),((12,1),1),[3,2,4,4,4]),
     (((12,1),1),((6,6),3),[5,2,1,1,1]),(((6,6),3),((7,5),4),[0,4,3,3,3]),
     (((7,5),4),((12,0),4),[6,6,4,4,4]),(((12,0),4),((7,4),5),[5,3,4,4,4]),
     (((7,4),5),((9,3),4),[8,4,5,5,5]),(((9,3),4),((11,2),7),[9,4,4,4,4]),
     (((11,2),7),((10,2),2),[2,8,7,7,7]),(((10,2),2),((11,1),8),[0,0,2,2,2]),
     (((11,1),8),((10,1),1),[1,7,8,8,8]),(((10,1),1),((8,3),3),[7,1,1,1,1]),
     (((8,3),3),((6,5),5),[7,4,3,3,3]),(((6,5),5),((6,4),7),[7,3,5,5,5]),
     (((6,4),7),((11,0),7),[9,9,7,7,7]),(((11,0),7),((10,0),1),[6,9,7,7,7]),
     (((10,0),1),((9,2),2),[8,1,1,1,1]),(((9,2),2),((9,1),7),[3,9,1,2,2]),
     (((9,1),7),((7,3),3),[1,8,7,7,7]),(((7,3),3),((5,5),8),[6,3,3,3,3]),
     (((5,5),8),((8,2),6),[2,8,8,8,8]),(((8,2),6),((8,1),5),[1,9,6,6,6]),
     (((8,1),5),((5,4),6),[6,4,5,5,5]),(((5,4),6),((4,4),2),[2,7,6,6,6]),
     (((4,4),2),((9,0),5),[1,5,2,2,2]),(((9,0),5),((6,3),6),[2,6,5,5,5]),
     (((6,3),6),((8,0),9),[0,4,6,6,6]),(((8,0),9),((7,2),4),[6,9,9,9,9]),
     (((7,2),4),((7,1),6),[8,5,4,4,4]),(((7,1),6),((5,3),2),[0,7,6,6,6]),
     (((5,3),2),((7,0),5),[7,0,2,2,2]),(((7,0),5),((6,2),4),[8,4,5,5,5]),
     (((6,2),4),((4,3),0),[0,4,4,4,4]),(((4,3),0),((6,1),4),[8,2,0,0,0]),
     (((6,1),4),((6,0),1),[5,1,4,4,4]),(((6,0),1),((5,2),5),[7,0,1,1,1]),
     (((5,2),5),((5,1),7),[9,6,5,5,5]),(((5,1),7),((4,2),2),[2,8,7,7,7]),
     (((4,2),2),((4,1),4),[4,0,2,2,2]),(((4,1),4),((3,3),3),[5,4,4,4,4]),
     (((3,3),3),((5,0),6),[8,1,3,3,3]),(((5,0),6),((4,0),9),[4,8,6,6,6]),
     (((4,0),9),((3,2),2),[8,9,9,9,9]),(((3,2),2),((3,1),3),[9,2,2,2,2]),
     (((3,1),3),((3,0),0),[6,2,3,3,3]),(((3,0),0),((2,2),8),[0,0,0,0,0]),
     (((2,2),8),((2,1),7),[1,8,8,8,8]),(((2,1),7),((1,1),0),[2,9,7,7,7]),
     (((1,1),0),((2,0),3),[7,0,0,0,0]),(((2,0),3),((1,0),0),[4,0,3,3,3]),
     (((1,0),0),((0,0),0),[5,1,0,0,0])] ?_
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma stored090 :
    let b : List ℤ := [7,-3,-14,3,1,-10,-3,10,1,10]
    let lo : ℕ := 0
    let hi : ℕ := 2
    let G := fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))
    let m : ℤ := 9
    ∀ q p : ℕ → ℤ, (∀ w r : ℕ → ℤ, G w r →
        5 ≤ ∑ j ∈ Finset.range 10, (w j * q j + r j * p j)) →
      ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 → ((Nat.digits 10 v).count d : ℤ) =
        b.getD d 0 + ∑ j ∈ Finset.range 10, (
          (if j=0 then 180000 else (if 0<d ∧ d≤j then 180000 else 0))*q j +
          (if j=0 then if d=0 then 2 else 0 else if j=1 then (if d=0 then -m else if d=1 then m else 0) else if d=0 then (j:ℤ)-1 else if d=1 then -(j:ℤ) else if d=j then 1 else 0)*p j) := by
  refine pipeline 15 5 9
    (let lo : ℕ := 0
     let hi : ℕ := 2
     fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))) [-8,3,-2,-1,-8,-5,4,1,6,4,-5,-1,1,4,13] [7,-3,-14,3,1,-10,-3,10,1,10]
    [[0,0,0,0,0,0,0,0,0,0],
     [31190,3389,-11640,-9175,-13872,-9079,8046,53011,61991,71044],
     [77527,19382,8659,8185,22976,19060,31112,84740,61843,68818],
     [152543,9429,15173,44242,60560,65603,69724,131857,150396,164106],
     [166286,18296,40264,81620,67526,80200,84175,156652,173071,187224],
     [278694,43095,66754,130254,154775,175877,206086,240987,250202,286268],
     [341018,36618,65150,108749,137917,167668,203247,234916,308662,317288],
     [342682,41280,72868,113616,143486,181144,224951,274204,320363,333920],
     [465761,52901,100073,164900,221592,267175,306213,355281,418855,441314],
     [612580,62855,122602,222398,248897,338621,369201,442551,548089,570372],
     [653824,75178,145990,227991,300681,357928,423668,460436,578453,596504],
     [655142,78477,154390,231885,307580,363585,434169,500951,576314,598568],
     [837316,92649,178024,272820,357617,431167,507722,583489,661268,749312],
     [890907,92840,190417,294795,362184,481182,520775,591070,780768,819806],
     [900000,90000,180000,270000,360000,450000,540000,630000,720000,810000]]
    [[0,0,0,0,0,0,0,0,0,0],
     [-6,8,5,-7,-3,3,2,-4,-2,-2],
     [0,1,-3,0,5,4,4,-5,-6,1],
     [-4,5,0,-4,1,0,2,-1,-2,-2],
     [-5,7,3,-6,-3,-1,0,0,0,-3],
     [-7,8,4,-6,-5,-5,-2,1,1,-7],
     [1,1,-8,0,6,-4,1,3,-2,-1],
     [-3,5,-10,-2,11,-1,6,-3,-9,-3],
     [3,2,-3,-2,3,4,2,-2,-3,4],
     [0,4,2,-5,-4,-1,-2,4,4,1],
     [3,4,2,-6,1,12,5,-6,-3,9],
     [-2,8,2,-9,3,12,8,-8,-6,6],
     [-2,5,-2,-5,5,5,6,-4,-5,2],
     [7,-1,1,-1,-5,0,-5,5,6,5],
     [1,0,0,0,0,0,0,0,0,0]]
    37
    [(((14,14),5),((14,13),6),[8,7,5,5,5]),(((14,13),6),((13,13),2),[0,7,6,6,6]),
     (((13,13),2),((14,12),0),[8,2,2,2,2]),(((14,12),0),((13,12),7),[1,0,0,0,0]),
     (((13,12),7),((12,12),9),[7,7,7,7,7]),(((12,12),9),((14,11),2),[4,9,9,9,9]),
     (((14,11),2),((14,10),3),[3,9,1,2,2]),(((14,10),3),((13,11),5),[1,3,3,3,3]),
     (((13,11),5),((13,10),6),[6,4,5,5,5]),(((13,10),6),((14,9),7),[9,8,6,6,6]),
     (((14,9),7),((13,9),8),[4,8,7,7,7]),(((13,9),8),((12,11),4),[8,8,8,8,8]),
     (((12,11),4),((12,10),2),[2,4,4,4,4]),(((12,10),2),((12,9),0),[4,2,2,2,2]),
     (((12,9),0),((14,8),6),[4,3,0,0,0]),(((14,8),6),((13,8),3),[7,7,6,6,6]),
     (((13,8),3),((11,11),5),[3,3,3,3,3]),(((11,11),5),((11,10),7),[7,5,5,5,5]),
     (((11,10),7),((10,10),3),[3,8,7,7,7]),(((10,10),3),((12,8),9),[5,3,3,3,3]),
     (((12,8),9),((11,9),2),[8,9,9,9,9]),(((11,9),2),((10,9),3),[3,1,2,2,2]),
     (((10,9),3),((14,7),1),[9,3,3,3,3]),(((14,7),1),((14,6),2),[4,3,1,1,1]),
     (((14,6),2),((13,7),0),[4,2,2,2,2]),(((13,7),0),((13,6),1),[7,0,0,0,0]),
     (((13,6),1),((9,9),6),[4,1,1,1,1]),(((9,9),6),((12,7),1),[7,6,6,6,6]),
     (((12,7),1),((14,5),2),[2,8,0,1,1]),(((14,5),2),((12,6),9),[3,2,2,2,2]),
     (((12,6),9),((13,5),1),[1,9,9,9,9]),(((13,5),1),((11,8),4),[8,0,1,1,1]),
     (((11,8),4),((10,8),1),[1,3,4,4,4]),(((10,8),1),((12,5),8),[8,0,1,1,1]),
     (((12,5),8),((9,8),5),[9,9,8,8,8]),(((9,8),5),((14,4),3),[9,0,5,5,5]),
     (((14,4),3),((13,4),1),[9,1,3,3,3]),(((13,4),1),((14,3),3),[5,0,1,1,1]),
     (((14,3),3),((13,3),5),[1,3,3,3,3]),(((13,3),5),((12,4),9),[1,5,5,5,5]),
     (((12,4),9),((11,7),5),[9,9,9,9,9]),(((11,7),5),((10,7),3),[3,5,5,5,5]),
     (((10,7),3),((11,6),5),[1,3,3,3,3]),(((11,6),5),((10,6),6),[6,4,5,5,5]),
     (((10,6),6),((12,3),2),[6,6,6,6,6]),(((12,3),2),((14,2),6),[0,1,2,2,2]),
     (((14,2),6),((13,2),1),[3,6,6,6,6]),(((13,2),1),((9,7),8),[2,1,1,1,1]),
     (((9,7),8),((9,6),0),[6,9,8,8,8]),(((9,6),0),((11,5),2),[2,0,0,0,0]),
     (((11,5),2),((10,5),3),[3,3,2,2,2]),(((10,5),3),((8,8),3),[1,4,3,3,3]),
     (((8,8),3),((14,1),6),[0,5,3,3,3]),(((14,1),6),((13,1),9),[1,7,6,6,6]),
     (((13,1),9),((12,2),1),[9,9,9,9,9]),(((12,2),1),((14,0),2),[9,6,0,1,1]),
     (((14,0),2),((9,5),3),[3,1,2,2,2]),(((9,5),3),((13,0),4),[0,2,3,3,3]),
     (((13,0),4),((12,1),7),[5,4,4,4,4]),(((12,1),7),((12,0),5),[4,7,7,7,7]),
     (((12,0),5),((11,4),1),[9,5,5,5,5]),(((11,4),1),((10,4),8),[8,2,1,1,1]),
     (((10,4),8),((8,7),5),[1,9,8,8,8]),(((8,7),5),((11,3),0),[6,5,5,5,5]),
     (((11,3),0),((8,6),6),[0,1,0,0,0]),(((8,6),6),((10,3),8),[8,6,6,6,6]),
     (((10,3),8),((9,4),6),[4,7,8,8,8]),(((9,4),6),((9,3),8),[4,6,6,6,6]),
     (((9,3),8),((8,5),5),[5,7,8,8,8]),(((8,5),5),((11,2),4),[6,5,5,5,5]),
     (((11,2),4),((10,2),8),[8,4,4,4,4]),(((10,2),8),((9,2),3),[5,8,8,8,8]),
     (((9,2),3),((11,1),0),[2,3,3,3,3]),(((11,1),0),((7,7),2),[0,0,0,0,0]),
     (((7,7),2),((10,1),5),[5,1,2,2,2]),(((10,1),5),((7,6),3),[7,5,5,5,5]),
     (((7,6),3),((6,6),8),[6,3,3,3,3]),(((6,6),8),((11,0),1),[2,9,8,8,8]),
     (((11,0),1),((10,0),2),[7,2,1,1,1]),(((10,0),2),((9,1),5),[7,2,2,2,2]),
     (((9,1),5),((8,4),2),[4,3,5,5,5]),(((8,4),2),((7,5),9),[9,1,2,2,2]),
     (((7,5),9),((6,5),1),[1,9,9,9,9]),(((6,5),1),((8,3),4),[8,0,1,1,1]),
     (((8,3),4),((9,0),5),[1,3,4,4,4]),(((9,0),5),((5,5),1),[1,6,5,5,5]),
     (((5,5),1),((8,2),7),[5,0,1,1,1]),(((8,2),7),((7,4),2),[4,7,7,7,7]),
     (((7,4),2),((6,4),0),[8,0,2,2,2]),(((6,4),0),((8,1),9),[7,0,0,0,0]),
     (((8,1),9),((7,3),5),[9,9,9,9,9]),(((7,3),5),((6,3),7),[3,5,5,5,5]),
     (((6,3),7),((8,0),4),[8,5,7,7,7]),(((8,0),4),((5,4),2),[2,6,4,4,4]),
     (((5,4),2),((5,3),4),[4,2,2,2,2]),(((5,3),4),((7,2),5),[3,4,4,4,4]),
     (((7,2),5),((6,2),0),[2,5,5,5,5]),(((6,2),0),((7,1),3),[1,0,0,0,0]),
     (((7,1),3),((6,1),6),[8,3,3,3,3]),(((6,1),6),((5,2),1),[1,7,6,6,6]),
     (((5,2),1),((7,0),8),[7,0,1,1,1]),(((7,0),8),((6,0),0),[6,7,8,8,8]),
     (((6,0),0),((4,4),2),[4,1,0,0,0]),(((4,4),2),((4,3),7),[5,2,2,2,2]),
     (((4,3),7),((5,1),1),[1,7,7,7,7]),(((5,1),1),((3,3),3),[1,1,1,1,1]),
     (((3,3),3),((5,0),4),[9,4,3,3,3]),(((5,0),4),((4,2),5),[1,5,4,4,4]),
     (((4,2),5),((3,2),4),[6,5,5,5,5]),(((3,2),4),((4,1),7),[3,3,4,4,4]),
     (((4,1),7),((3,1),4),[6,7,7,7,7]),(((3,1),4),((4,0),2),[0,7,4,4,4]),
     (((4,0),2),((2,2),1),[3,2,2,2,2]),(((2,2),1),((3,0),3),[4,1,1,1,1]),
     (((3,0),3),((2,1),6),[0,3,3,3,3]),(((2,1),6),((2,0),1),[3,7,6,6,6]),
     (((2,0),1),((1,1),1),[3,1,1,1,1]),(((1,1),1),((1,0),4),[1,0,1,1,1]),
     (((1,0),4),((0,0),0),[6,5,4,4,4])] ?_
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma stored091 :
    let b : List ℤ := [5,-2,-15,5,1,-9,-4,11,3,8]
    let lo : ℕ := 0
    let hi : ℕ := 2
    let G := fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))
    let m : ℤ := 9
    ∀ q p : ℕ → ℤ, (∀ w r : ℕ → ℤ, G w r →
        5 ≤ ∑ j ∈ Finset.range 10, (w j * q j + r j * p j)) →
      ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 → ((Nat.digits 10 v).count d : ℤ) =
        b.getD d 0 + ∑ j ∈ Finset.range 10, (
          (if j=0 then 180000 else (if 0<d ∧ d≤j then 180000 else 0))*q j +
          (if j=0 then if d=0 then 2 else 0 else if j=1 then (if d=0 then -m else if d=1 then m else 0) else if d=0 then (j:ℤ)-1 else if d=1 then -(j:ℤ) else if d=j then 1 else 0)*p j) := by
  refine pipeline 15 5 9
    (let lo : ℕ := 0
     let hi : ℕ := 2
     fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))) [-8,3,-2,-1,-8,-5,4,1,6,4,-5,-1,1,4,49] [5,-2,-15,5,1,-9,-4,11,3,8]
    [[0,0,0,0,0,0,0,0,0,0],
     [31190,3389,-11640,-9175,-13872,-9079,8046,53011,61991,71044],
     [77527,19382,8659,8185,22976,19060,31112,84740,61843,68818],
     [152543,9429,15173,44242,60560,65603,69724,131857,150396,164106],
     [166286,18296,40264,81620,67526,80200,84175,156652,173071,187224],
     [278694,43095,66754,130254,154775,175877,206086,240987,250202,286268],
     [341018,36618,65150,108749,137917,167668,203247,234916,308662,317288],
     [342682,41280,72868,113616,143486,181144,224951,274204,320363,333920],
     [465761,52901,100073,164900,221592,267175,306213,355281,418855,441314],
     [612580,62855,122602,222398,248897,338621,369201,442551,548089,570372],
     [653824,75178,145990,227991,300681,357928,423668,460436,578453,596504],
     [655142,78477,154390,231885,307580,363585,434169,500951,576314,598568],
     [837316,92649,178024,272820,357617,431167,507722,583489,661268,749312],
     [890907,92840,190417,294795,362184,481182,520775,591070,780768,819806],
     [900000,90000,180000,270000,360000,450000,540000,630000,720000,810000]]
    [[0,0,0,0,0,0,0,0,0,0],
     [-6,8,5,-7,-3,3,2,-4,-2,-2],
     [0,1,-3,0,5,4,4,-5,-6,1],
     [-4,5,0,-4,1,0,2,-1,-2,-2],
     [-5,7,3,-6,-3,-1,0,0,0,-3],
     [-7,8,4,-6,-5,-5,-2,1,1,-7],
     [1,1,-8,0,6,-4,1,3,-2,-1],
     [-3,5,-10,-2,11,-1,6,-3,-9,-3],
     [3,2,-3,-2,3,4,2,-2,-3,4],
     [0,4,2,-5,-4,-1,-2,4,4,1],
     [3,4,2,-6,1,12,5,-6,-3,9],
     [-2,8,2,-9,3,12,8,-8,-6,6],
     [-2,5,-2,-5,5,5,6,-4,-5,2],
     [7,-1,1,-1,-5,0,-5,5,6,5],
     [1,0,0,0,0,0,0,0,0,0]]
    533
    [(((14,14),5),((14,13),6),[2,4,6,5,5]),(((14,13),6),((13,13),2),[0,7,6,6,6]),
     (((13,13),2),((14,12),0),[4,4,2,2,2]),(((14,12),0),((13,12),7),[1,0,0,0,0]),
     (((13,12),7),((12,12),9),[7,7,7,7,7]),(((12,12),9),((14,11),2),[8,7,9,9,9]),
     (((14,11),2),((14,10),3),[3,1,1,2,2]),(((14,10),3),((13,11),5),[1,3,3,3,3]),
     (((13,11),5),((13,10),6),[6,4,5,5,5]),(((13,10),6),((14,9),7),[3,5,7,6,6]),
     (((14,9),7),((13,9),8),[4,8,7,7,7]),(((13,9),8),((12,11),4),[8,8,8,8,8]),
     (((12,11),4),((12,10),2),[2,4,4,4,4]),(((12,10),2),((12,9),0),[4,2,2,2,2]),
     (((12,9),0),((14,8),6),[0,3,1,0,0]),(((14,8),6),((13,8),3),[7,7,6,6,6]),
     (((13,8),3),((11,11),5),[3,3,3,3,3]),(((11,11),5),((11,10),7),[7,5,5,5,5]),
     (((11,10),7),((10,10),3),[3,8,7,7,7]),(((10,10),3),((12,8),9),[5,3,3,3,3]),
     (((12,8),9),((11,9),2),[8,9,9,9,9]),(((11,9),2),((10,9),3),[3,1,2,2,2]),
     (((10,9),3),((14,7),1),[5,5,3,3,3]),(((14,7),1),((14,6),2),[8,9,1,1,1]),
     (((14,6),2),((13,7),0),[4,2,2,2,2]),(((13,7),0),((13,6),1),[7,0,0,0,0]),
     (((13,6),1),((9,9),6),[4,1,1,1,1]),(((9,9),6),((12,7),1),[7,6,6,6,6]),
     (((12,7),1),((14,5),2),[2,0,0,1,1]),(((14,5),2),((12,6),9),[3,2,2,2,2]),
     (((12,6),9),((13,5),1),[1,9,9,9,9]),(((13,5),1),((11,8),4),[8,0,1,1,1]),
     (((11,8),4),((10,8),1),[1,3,4,4,4]),(((10,8),1),((12,5),8),[8,0,1,1,1]),
     (((12,5),8),((9,8),5),[9,9,8,8,8]),(((9,8),5),((14,4),3),[1,8,3,5,5]),
     (((14,4),3),((13,4),1),[9,1,3,3,3]),(((13,4),1),((14,3),3),[9,8,0,1,1]),
     (((14,3),3),((13,3),5),[1,3,3,3,3]),(((13,3),5),((12,4),9),[1,5,5,5,5]),
     (((12,4),9),((11,7),5),[9,9,9,9,9]),(((11,7),5),((10,7),3),[3,5,5,5,5]),
     (((10,7),3),((11,6),5),[1,3,3,3,3]),(((11,6),5),((10,6),6),[6,4,5,5,5]),
     (((10,6),6),((12,3),2),[6,6,6,6,6]),(((12,3),2),((14,2),6),[8,7,1,2,2]),
     (((14,2),6),((13,2),1),[3,6,6,6,6]),(((13,2),1),((9,7),8),[2,1,1,1,1]),
     (((9,7),8),((9,6),0),[6,9,8,8,8]),(((9,6),0),((11,5),2),[2,0,0,0,0]),
     (((11,5),2),((10,5),3),[3,3,2,2,2]),(((10,5),3),((8,8),3),[1,4,3,3,3]),
     (((8,8),3),((14,1),6),[8,9,3,3,3]),(((14,1),6),((13,1),9),[1,7,6,6,6]),
     (((13,1),9),((12,2),1),[9,9,9,9,9]),(((12,2),1),((14,0),2),[3,5,9,0,1]),
     (((14,0),2),((9,5),3),[3,1,2,2,2]),(((9,5),3),((13,0),4),[0,2,3,3,3]),
     (((13,0),4),((12,1),7),[5,4,4,4,4]),(((12,1),7),((12,0),5),[4,7,7,7,7]),
     (((12,0),5),((11,4),1),[9,5,5,5,5]),(((11,4),1),((10,4),8),[8,2,1,1,1]),
     (((10,4),8),((8,7),5),[1,9,8,8,8]),(((8,7),5),((11,3),0),[6,5,5,5,5]),
     (((11,3),0),((8,6),6),[0,1,0,0,0]),(((8,6),6),((10,3),8),[8,6,6,6,6]),
     (((10,3),8),((9,4),6),[4,7,8,8,8]),(((9,4),6),((9,3),8),[4,6,6,6,6]),
     (((9,3),8),((8,5),5),[5,7,8,8,8]),(((8,5),5),((11,2),4),[6,5,5,5,5]),
     (((11,2),4),((10,2),8),[8,4,4,4,4]),(((10,2),8),((9,2),3),[5,8,8,8,8]),
     (((9,2),3),((11,1),0),[2,3,3,3,3]),(((11,1),0),((7,7),2),[0,0,0,0,0]),
     (((7,7),2),((10,1),5),[5,1,2,2,2]),(((10,1),5),((7,6),3),[7,5,5,5,5]),
     (((7,6),3),((6,6),8),[6,3,3,3,3]),(((6,6),8),((11,0),1),[2,9,8,8,8]),
     (((11,0),1),((10,0),2),[7,2,1,1,1]),(((10,0),2),((9,1),5),[7,2,2,2,2]),
     (((9,1),5),((8,4),2),[4,3,5,5,5]),(((8,4),2),((7,5),9),[9,1,2,2,2]),
     (((7,5),9),((6,5),1),[1,9,9,9,9]),(((6,5),1),((8,3),4),[8,0,1,1,1]),
     (((8,3),4),((9,0),5),[1,3,4,4,4]),(((9,0),5),((5,5),1),[1,6,5,5,5]),
     (((5,5),1),((8,2),7),[5,0,1,1,1]),(((8,2),7),((7,4),2),[4,7,7,7,7]),
     (((7,4),2),((6,4),0),[8,0,2,2,2]),(((6,4),0),((8,1),9),[7,0,0,0,0]),
     (((8,1),9),((7,3),5),[9,9,9,9,9]),(((7,3),5),((6,3),7),[3,5,5,5,5]),
     (((6,3),7),((8,0),4),[8,5,7,7,7]),(((8,0),4),((5,4),2),[2,6,4,4,4]),
     (((5,4),2),((5,3),4),[4,2,2,2,2]),(((5,3),4),((7,2),5),[3,4,4,4,4]),
     (((7,2),5),((6,2),0),[2,5,5,5,5]),(((6,2),0),((7,1),3),[1,0,0,0,0]),
     (((7,1),3),((6,1),6),[8,3,3,3,3]),(((6,1),6),((5,2),1),[1,7,6,6,6]),
     (((5,2),1),((7,0),8),[7,0,1,1,1]),(((7,0),8),((6,0),0),[6,7,8,8,8]),
     (((6,0),0),((4,4),2),[4,1,0,0,0]),(((4,4),2),((4,3),7),[5,2,2,2,2]),
     (((4,3),7),((5,1),1),[1,7,7,7,7]),(((5,1),1),((3,3),3),[1,1,1,1,1]),
     (((3,3),3),((5,0),4),[9,4,3,3,3]),(((5,0),4),((4,2),5),[1,5,4,4,4]),
     (((4,2),5),((3,2),4),[6,5,5,5,5]),(((3,2),4),((4,1),7),[3,3,4,4,4]),
     (((4,1),7),((3,1),4),[6,7,7,7,7]),(((3,1),4),((4,0),2),[0,7,4,4,4]),
     (((4,0),2),((2,2),1),[3,2,2,2,2]),(((2,2),1),((3,0),3),[4,1,1,1,1]),
     (((3,0),3),((2,1),6),[0,3,3,3,3]),(((2,1),6),((2,0),1),[3,7,6,6,6]),
     (((2,0),1),((1,1),1),[3,1,1,1,1]),(((1,1),1),((1,0),4),[1,0,1,1,1]),
     (((1,0),4),((0,0),0),[6,5,4,4,4])] ?_
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma stored230 :
    let b : List ℤ := [13,-12,9,-8,2,-3,-9,1,0,9]
    let lo : ℕ := 2
    let hi : ℕ := 9
    let G := fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))
    let m : ℤ := 3
    ∀ q p : ℕ → ℤ, (∀ w r : ℕ → ℤ, G w r →
        5 ≤ ∑ j ∈ Finset.range 10, (w j * q j + r j * p j)) →
      ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 → ((Nat.digits 10 v).count d : ℤ) =
        b.getD d 0 + ∑ j ∈ Finset.range 10, (
          (if j=0 then 180000 else (if 0<d ∧ d≤j then 180000 else 0))*q j +
          (if j=0 then if d=0 then 2 else 0 else if j=1 then (if d=0 then -m else if d=1 then m else 0) else if d=0 then (j:ℤ)-1 else if d=1 then -(j:ℤ) else if d=j then 1 else 0)*p j) := by
  refine pipeline 18 8 3
    (let lo : ℕ := 2
     let hi : ℕ := 9
     fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))) [1,-1,7,5,-3,8,-6,8,-5,7,1,-1,-2,-2,-6,-5,-5,11] [13,-12,9,-8,2,-3,-9,1,0,9]
    [[0,0,0,0,0,0,0,0,0,0],
     [5216,-94,-4006,15608,14179,15980,15900,20859,39622,32287],
     [48463,22800,24685,42713,50629,48822,53887,60765,77920,67051],
     [167371,16677,44141,80561,86507,94604,111396,137863,156296,169206],
     [194959,32569,45200,73494,95392,110476,133082,162571,184422,204572],
     [250661,22912,55993,82815,111697,133861,166568,194480,219079,229090],
     [268519,23047,49148,80940,108415,137851,173877,197021,222949,249450],
     [361122,30585,79328,118571,158052,195434,214617,268792,303511,329455],
     [372173,39775,68236,112567,154418,193887,237663,287862,321588,349851],
     [491957,42294,87045,146289,203338,243131,299290,359182,403045,446403],
     [539214,58944,100237,180700,230279,290848,345250,418287,464593,497960],
     [581509,60352,119487,178684,241830,299991,360730,428744,486430,528811],
     [686042,73829,135410,222864,301725,353122,421693,516850,582428,632302],
     [726479,75200,142603,216933,296322,371501,449624,519072,588921,664383],
     [761844,80152,141032,236556,323980,398789,471285,554840,625761,695027],
     [823151,91108,162501,240694,337311,412348,496479,599818,676193,744851],
     [841348,86842,167587,252527,357994,449073,533547,624261,689969,761080],
     [900000,90000,180000,270000,360000,450000,540000,630000,720000,810000]]
    [[0,0,0,0,0,0,0,0,0,0],
     [-2,-1,-2,1,1,-2,-3,1,-3,2],
     [-4,-6,-2,2,3,-4,-8,0,-4,0],
     [-2,-4,-2,2,5,-4,-4,0,-3,4],
     [2,0,-1,-1,-2,2,-1,0,-2,-4],
     [6,2,-3,-2,1,7,4,0,-3,-1],
     [-2,-3,-2,5,5,-2,-2,-5,-3,4],
     [-2,0,3,4,0,-3,0,-5,7,0],
     [3,-2,-3,-2,3,3,-1,1,-5,-1],
     [-1,-1,1,2,-1,-4,-1,3,3,3],
     [-1,2,0,4,-1,-4,1,-2,0,4],
     [-1,-1,2,1,-1,-5,-1,1,1,1],
     [3,5,-2,1,-2,1,4,0,-2,3],
     [0,1,0,1,0,-3,0,1,2,3],
     [7,1,-3,-4,0,3,3,6,-6,1],
     [5,3,-3,-1,-2,4,3,3,-3,1],
     [4,5,-2,-1,-3,3,4,3,-1,2],
     [1,0,0,0,0,0,0,0,0,0]]
    26
    [(((17,17),8),((17,16),4),[4,6,8,8,8]),(((17,16),4),((17,15),0),[0,2,4,4,4]),
     (((17,15),0),((16,16),5),[5,0,0,0,0]),(((16,16),5),((16,15),6),[6,6,5,5,5]),
     (((16,15),6),((17,14),3),[7,3,6,6,6]),(((17,14),3),((15,15),8),[8,3,3,3,3]),
     (((15,15),8),((17,13),1),[9,7,8,8,8]),(((17,13),1),((16,14),4),[4,2,1,1,1]),
     (((16,14),4),((17,12),6),[4,3,4,4,4]),(((17,12),6),((15,14),0),[0,8,6,6,6]),
     (((15,14),0),((16,13),4),[4,0,0,0,0]),(((16,13),4),((15,13),8),[8,4,4,4,4]),
     (((15,13),8),((16,12),3),[3,9,8,8,8]),(((16,12),3),((14,14),3),[1,4,3,3,3]),
     (((14,14),3),((15,12),7),[7,3,3,3,3]),(((15,12),7),((14,13),1),[3,8,7,7,7]),
     (((14,13),1),((17,11),2),[6,0,1,1,1]),(((17,11),2),((13,13),1),[3,2,2,2,2]),
     (((13,13),1),((14,12),4),[6,1,1,1,1]),(((14,12),4),((17,10),3),[9,4,4,4,4]),
     (((17,10),3),((16,11),5),[5,3,3,3,3]),(((16,11),5),((13,12),3),[7,5,5,5,5]),
     (((13,12),3),((15,11),5),[5,3,3,3,3]),(((15,11),5),((17,9),7),[9,8,5,5,5]),
     (((17,9),7),((16,10),5),[5,7,7,7,7]),(((16,10),5),((12,12),4),[6,5,5,5,5]),
     (((12,12),4),((15,10),2),[2,4,4,4,4]),(((15,10),2),((14,11),8),[4,2,2,2,2]),
     (((14,11),8),((16,9),3),[3,7,8,8,8]),(((16,9),3),((15,9),7),[7,1,3,3,3]),
     (((15,9),7),((13,11),6),[8,7,7,7,7]),(((13,11),6),((14,10),9),[3,6,6,6,6]),
     (((14,10),9),((17,8),5),[5,7,9,9,9]),(((17,8),5),((12,11),4),[6,5,5,5,5]),
     (((12,11),4),((13,10),5),[3,4,4,4,4]),(((13,10),5),((17,7),6),[4,9,5,5,5]),
     (((17,7),6),((14,9),9),[7,4,6,6,6]),(((14,9),9),((12,10),1),[9,9,9,9,9]),
     (((12,10),1),((13,9),8),[4,0,1,1,1]),(((13,9),8),((16,8),9),[9,9,8,8,8]),
     (((16,8),9),((16,7),2),[2,8,9,9,9]),(((16,7),2),((15,8),3),[3,3,2,2,2]),
     (((15,8),3),((15,7),5),[5,1,3,3,3]),(((15,7),5),((12,9),3),[9,4,5,5,5]),
     (((12,9),3),((17,6),0),[4,0,3,3,3]),(((17,6),0),((11,11),2),[0,0,0,0,0]),
     (((11,11),2),((17,5),3),[1,6,2,2,2]),(((17,5),3),((14,8),6),[6,4,3,3,3]),
     (((14,8),6),((14,7),3),[5,4,6,6,6]),(((14,7),3),((11,10),8),[2,3,3,3,3]),
     (((11,10),8),((16,6),2),[2,0,9,8,8]),(((16,6),2),((13,8),6),[6,2,2,2,2]),
     (((13,8),6),((17,4),9),[1,5,6,6,6]),(((17,4),9),((16,5),2),[2,8,9,9,9]),
     (((16,5),2),((15,6),5),[5,3,2,2,2]),(((15,6),5),((13,7),4),[8,4,5,5,5]),
     (((13,7),4),((10,10),6),[4,4,4,4,4]),(((10,10),6),((15,5),8),[8,4,6,6,6]),
     (((15,5),8),((11,9),7),[5,8,8,8,8]),(((11,9),7),((17,3),2),[2,0,8,7,7]),
     (((17,3),2),((12,8),6),[6,2,2,2,2]),(((12,8),6),((12,7),5),[9,5,6,6,6]),
     (((12,7),5),((16,4),2),[2,6,5,5,5]),(((16,4),2),((10,9),3),[5,2,2,2,2]),
     (((10,9),3),((14,6),3),[9,4,3,3,3]),(((14,6),3),((15,4),9),[9,3,3,3,3]),
     (((15,4),9),((14,5),6),[8,7,9,9,9]),(((14,5),6),((16,3),5),[5,5,6,6,6]),
     (((16,3),5),((13,6),8),[0,6,5,5,5]),(((13,6),8),((15,3),7),[7,7,8,8,8]),
     (((15,3),7),((9,9),6),[8,8,7,7,7]),(((9,9),6),((13,5),5),[9,5,6,6,6]),
     (((13,5),5),((14,4),5),[3,6,5,5,5]),(((14,4),5),((12,6),8),[0,6,5,5,5]),
     (((12,6),8),((11,8),1),[1,9,8,8,8]),(((11,8),1),((17,2),3),[5,4,1,1,1]),
     (((17,2),3),((11,7),7),[9,2,3,3,3]),(((11,7),7),((12,5),6),[0,7,7,7,7]),
     (((12,5),6),((14,3),3),[3,5,6,6,6]),(((14,3),3),((13,4),9),[5,3,3,3,3]),
     (((13,4),9),((10,8),7),[7,9,9,9,9]),(((10,8),7),((17,1),8),[2,7,7,7,7]),
     (((17,1),8),((10,7),4),[2,9,8,8,8]),(((10,7),4),((17,0),9),[2,5,4,4,4]),
     (((17,0),9),((13,3),5),[5,9,9,9,9]),(((13,3),5),((16,2),0),[0,4,5,5,5]),
     (((16,2),0),((12,4),6),[2,0,0,0,0]),(((12,4),6),((15,2),1),[1,5,6,6,6]),
     (((15,2),1),((9,8),5),[5,9,0,1,1]),(((9,8),5),((12,3),1),[1,5,5,5,5]),
     (((12,3),1),((9,7),0),[6,3,1,1,1]),(((9,7),0),((11,6),6),[2,0,0,0,0]),
     (((11,6),6),((16,1),8),[8,6,6,6,6]),(((16,1),8),((16,0),9),[4,8,8,8,8]),
     (((16,0),9),((11,5),4),[6,9,9,9,9]),(((11,5),4),((15,1),6),[6,4,4,4,4]),
     (((15,1),6),((15,0),7),[2,6,6,6,6]),(((15,0),7),((14,2),1),[9,5,7,7,7]),
     (((14,2),1),((10,6),4),[8,0,1,1,1]),(((10,6),4),((10,5),0),[8,4,4,4,4]),
     (((10,5),0),((11,4),3),[1,0,0,0,0]),(((11,4),3),((13,2),1),[7,2,3,3,3]),
     (((13,2),1),((14,1),7),[3,1,1,1,1]),(((14,1),7),((14,0),1),[3,7,7,7,7]),
     (((14,0),1),((9,6),4),[2,9,0,1,1]),(((9,6),4),((11,3),2),[2,4,4,4,4]),
     (((11,3),2),((8,8),7),[7,2,2,2,2]),(((8,8),7),((9,5),6),[2,0,8,7,7]),
     (((9,5),6),((12,2),4),[0,6,6,6,6]),(((12,2),4),((10,4),1),[3,4,4,4,4]),
     (((10,4),1),((8,7),3),[3,9,0,1,1]),(((8,7),3),((13,1),2),[4,3,3,3,3]),
     (((13,1),2),((13,0),6),[0,2,2,2,2]),(((13,0),6),((7,7),8),[0,8,6,6,6]),
     (((7,7),8),((10,3),1),[1,9,8,8,8]),(((10,3),1),((12,1),9),[1,1,1,1,1]),
     (((12,1),9),((9,4),6),[0,9,9,9,9]),(((9,4),6),((12,0),1),[5,6,6,6,6]),
     (((12,0),1),((9,3),6),[6,2,1,1,1]),(((9,3),6),((8,6),9),[9,7,6,6,6]),
     (((8,6),9),((11,2),8),[6,9,9,9,9]),(((11,2),8),((7,6),5),[7,6,8,8,8]),
     (((7,6),5),((8,5),7),[7,3,5,5,5]),(((8,5),7),((7,5),2),[6,0,8,7,7]),
     (((7,5),2),((10,2),3),[5,2,2,2,2]),(((10,2),3),((11,1),7),[3,3,3,3,3]),
     (((11,1),7),((11,0),0),[7,7,7,7,7]),(((11,0),0),((8,4),6),[6,0,0,0,0]),
     (((8,4),6),((7,4),9),[5,5,6,6,6]),(((7,4),9),((10,1),5),[9,9,9,9,9]),
     (((10,1),5),((9,2),3),[7,7,5,5,5]),(((9,2),3),((8,3),2),[2,2,3,3,3]),
     (((8,3),2),((10,0),0),[3,2,2,2,2]),(((10,0),0),((6,6),0),[8,0,0,0,0]),
     (((6,6),0),((7,3),7),[7,1,0,0,0]),(((7,3),7),((6,5),4),[6,5,7,7,7]),
     (((6,5),4),((5,5),6),[8,5,4,4,4]),(((5,5),6),((9,1),5),[3,6,6,6,6]),
     (((9,1),5),((9,0),0),[1,6,5,5,5]),(((9,0),0),((6,4),9),[7,0,0,0,0]),
     (((6,4),9),((5,4),3),[9,8,9,9,9]),(((5,4),3),((6,3),9),[9,1,3,3,3]),
     (((6,3),9),((8,2),4),[4,8,9,9,9]),(((8,2),4),((5,3),2),[2,6,4,4,4]),
     (((5,3),2),((7,2),1),[7,4,2,2,2]),(((7,2),1),((4,4),1),[3,1,1,1,1]),
     (((4,4),1),((8,1),3),[3,1,1,1,1]),(((8,1),3),((8,0),4),[9,2,3,3,3]),
     (((8,0),4),((7,1),8),[0,4,4,4,4]),(((7,1),8),((4,3),2),[2,8,8,8,8]),
     (((4,3),2),((7,0),4),[8,2,2,2,2]),(((7,0),4),((3,3),9),[9,4,4,4,4]),
     (((3,3),9),((6,2),3),[1,8,9,9,9]),(((6,2),3),((5,2),2),[8,5,3,3,3]),
     (((5,2),2),((6,1),8),[4,2,2,2,2]),(((6,1),8),((6,0),2),[4,8,8,8,8]),
     (((6,0),2),((5,1),6),[8,1,2,2,2]),(((5,1),6),((5,0),8),[2,7,6,6,6]),
     (((5,0),8),((4,2),5),[9,7,8,8,8]),(((4,2),5),((3,2),1),[1,7,5,5,5]),
     (((3,2),1),((4,1),4),[2,1,1,1,1]),(((4,1),4),((4,0),1),[2,4,4,4,4]),
     (((4,0),1),((3,1),8),[8,0,1,1,1]),(((3,1),8),((3,0),7),[2,9,8,8,8]),
     (((3,0),7),((2,2),6),[8,8,7,7,7]),(((2,2),6),((2,1),5),[3,6,6,6,6]),
     (((2,1),5),((2,0),0),[1,6,5,5,5]),(((2,0),0),((1,1),2),[0,0,0,0,0]),
     (((1,1),2),((1,0),4),[1,2,2,2,2]),(((1,0),4),((0,0),0),[5,4,4,4,4])] ?_
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma stored231 :
    let b : List ℤ := [18,-14,9,-8,0,-4,-12,2,4,8]
    let lo : ℕ := 2
    let hi : ℕ := 9
    let G := fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))
    let m : ℤ := 3
    ∀ q p : ℕ → ℤ, (∀ w r : ℕ → ℤ, G w r →
        5 ≤ ∑ j ∈ Finset.range 10, (w j * q j + r j * p j)) →
      ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 → ((Nat.digits 10 v).count d : ℤ) =
        b.getD d 0 + ∑ j ∈ Finset.range 10, (
          (if j=0 then 180000 else (if 0<d ∧ d≤j then 180000 else 0))*q j +
          (if j=0 then if d=0 then 2 else 0 else if j=1 then (if d=0 then -m else if d=1 then m else 0) else if d=0 then (j:ℤ)-1 else if d=1 then -(j:ℤ) else if d=j then 1 else 0)*p j) := by
  refine pipeline 18 8 3
    (let lo : ℕ := 2
     let hi : ℕ := 9
     fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))) [1,-1,7,5,-3,8,-6,8,-5,7,1,-1,-2,-2,-6,-5,-5,47] [18,-14,9,-8,0,-4,-12,2,4,8]
    [[0,0,0,0,0,0,0,0,0,0],
     [5216,-94,-4006,15608,14179,15980,15900,20859,39622,32287],
     [48463,22800,24685,42713,50629,48822,53887,60765,77920,67051],
     [167371,16677,44141,80561,86507,94604,111396,137863,156296,169206],
     [194959,32569,45200,73494,95392,110476,133082,162571,184422,204572],
     [250661,22912,55993,82815,111697,133861,166568,194480,219079,229090],
     [268519,23047,49148,80940,108415,137851,173877,197021,222949,249450],
     [361122,30585,79328,118571,158052,195434,214617,268792,303511,329455],
     [372173,39775,68236,112567,154418,193887,237663,287862,321588,349851],
     [491957,42294,87045,146289,203338,243131,299290,359182,403045,446403],
     [539214,58944,100237,180700,230279,290848,345250,418287,464593,497960],
     [581509,60352,119487,178684,241830,299991,360730,428744,486430,528811],
     [686042,73829,135410,222864,301725,353122,421693,516850,582428,632302],
     [726479,75200,142603,216933,296322,371501,449624,519072,588921,664383],
     [761844,80152,141032,236556,323980,398789,471285,554840,625761,695027],
     [823151,91108,162501,240694,337311,412348,496479,599818,676193,744851],
     [841348,86842,167587,252527,357994,449073,533547,624261,689969,761080],
     [900000,90000,180000,270000,360000,450000,540000,630000,720000,810000]]
    [[0,0,0,0,0,0,0,0,0,0],
     [-2,-1,-2,1,1,-2,-3,1,-3,2],
     [-4,-6,-2,2,3,-4,-8,0,-4,0],
     [-2,-4,-2,2,5,-4,-4,0,-3,4],
     [2,0,-1,-1,-2,2,-1,0,-2,-4],
     [6,2,-3,-2,1,7,4,0,-3,-1],
     [-2,-3,-2,5,5,-2,-2,-5,-3,4],
     [-2,0,3,4,0,-3,0,-5,7,0],
     [3,-2,-3,-2,3,3,-1,1,-5,-1],
     [-1,-1,1,2,-1,-4,-1,3,3,3],
     [-1,2,0,4,-1,-4,1,-2,0,4],
     [-1,-1,2,1,-1,-5,-1,1,1,1],
     [3,5,-2,1,-2,1,4,0,-2,3],
     [0,1,0,1,0,-3,0,1,2,3],
     [7,1,-3,-4,0,3,3,6,-6,1],
     [5,3,-3,-1,-2,4,3,3,-3,1],
     [4,5,-2,-1,-3,3,4,3,-1,2],
     [1,0,0,0,0,0,0,0,0,0]]
    490
    [(((17,17),8),((17,16),4),[4,8,7,8,8]),(((17,16),4),((17,15),0),[0,4,3,4,4]),
     (((17,15),0),((16,16),5),[5,0,0,0,0]),(((16,16),5),((16,15),6),[6,6,5,5,5]),
     (((16,15),6),((17,14),3),[1,4,5,6,6]),(((17,14),3),((15,15),8),[8,3,3,3,3]),
     (((15,15),8),((17,13),1),[7,4,8,8,8]),(((17,13),1),((16,14),4),[4,2,1,1,1]),
     (((16,14),4),((17,12),6),[2,0,4,4,4]),(((17,12),6),((15,14),0),[0,8,6,6,6]),
     (((15,14),0),((16,13),4),[4,0,0,0,0]),(((16,13),4),((15,13),8),[8,4,4,4,4]),
     (((15,13),8),((16,12),3),[3,9,8,8,8]),(((16,12),3),((14,14),3),[1,4,3,3,3]),
     (((14,14),3),((15,12),7),[7,3,3,3,3]),(((15,12),7),((14,13),1),[3,8,7,7,7]),
     (((14,13),1),((17,11),2),[0,9,0,1,1]),(((17,11),2),((13,13),1),[3,2,2,2,2]),
     (((13,13),1),((14,12),4),[6,1,1,1,1]),(((14,12),4),((17,10),3),[5,6,4,4,4]),
     (((17,10),3),((16,11),5),[5,3,3,3,3]),(((16,11),5),((13,12),3),[7,5,5,5,5]),
     (((13,12),3),((15,11),5),[5,3,3,3,3]),(((15,11),5),((17,9),7),[1,0,7,5,5]),
     (((17,9),7),((16,10),5),[5,7,7,7,7]),(((16,10),5),((12,12),4),[6,5,5,5,5]),
     (((12,12),4),((15,10),2),[2,4,4,4,4]),(((15,10),2),((14,11),8),[4,2,2,2,2]),
     (((14,11),8),((16,9),3),[3,7,8,8,8]),(((16,9),3),((15,9),7),[7,1,3,3,3]),
     (((15,9),7),((13,11),6),[8,7,7,7,7]),(((13,11),6),((14,10),9),[3,6,6,6,6]),
     (((14,10),9),((17,8),5),[5,9,8,9,9]),(((17,8),5),((12,11),4),[6,5,5,5,5]),
     (((12,11),4),((13,10),5),[3,4,4,4,4]),(((13,10),5),((17,7),6),[2,2,7,5,5]),
     (((17,7),6),((14,9),9),[7,4,6,6,6]),(((14,9),9),((12,10),1),[9,9,9,9,9]),
     (((12,10),1),((13,9),8),[4,0,1,1,1]),(((13,9),8),((16,8),9),[9,9,8,8,8]),
     (((16,8),9),((16,7),2),[2,8,9,9,9]),(((16,7),2),((15,8),3),[3,3,2,2,2]),
     (((15,8),3),((15,7),5),[5,1,3,3,3]),(((15,7),5),((12,9),3),[9,4,5,5,5]),
     (((12,9),3),((17,6),0),[8,0,2,3,3]),(((17,6),0),((11,11),2),[0,0,0,0,0]),
     (((11,11),2),((17,5),3),[9,8,3,2,2]),(((17,5),3),((14,8),6),[6,4,3,3,3]),
     (((14,8),6),((14,7),3),[5,4,6,6,6]),(((14,7),3),((11,10),8),[2,3,3,3,3]),
     (((11,10),8),((16,6),2),[2,0,9,8,8]),(((16,6),2),((13,8),6),[6,2,2,2,2]),
     (((13,8),6),((17,4),9),[3,0,6,6,6]),(((17,4),9),((16,5),2),[2,8,9,9,9]),
     (((16,5),2),((15,6),5),[5,3,2,2,2]),(((15,6),5),((13,7),4),[8,4,5,5,5]),
     (((13,7),4),((10,10),6),[4,4,4,4,4]),(((10,10),6),((15,5),8),[8,4,6,6,6]),
     (((15,5),8),((11,9),7),[5,8,8,8,8]),(((11,9),7),((17,3),2),[2,8,8,7,7]),
     (((17,3),2),((12,8),6),[6,2,2,2,2]),(((12,8),6),((12,7),5),[9,5,6,6,6]),
     (((12,7),5),((16,4),2),[2,6,5,5,5]),(((16,4),2),((10,9),3),[5,2,2,2,2]),
     (((10,9),3),((14,6),3),[9,4,3,3,3]),(((14,6),3),((15,4),9),[9,3,3,3,3]),
     (((15,4),9),((14,5),6),[8,7,9,9,9]),(((14,5),6),((16,3),5),[5,5,6,6,6]),
     (((16,3),5),((13,6),8),[0,6,5,5,5]),(((13,6),8),((15,3),7),[7,7,8,8,8]),
     (((15,3),7),((9,9),6),[8,8,7,7,7]),(((9,9),6),((13,5),5),[9,5,6,6,6]),
     (((13,5),5),((14,4),5),[3,6,5,5,5]),(((14,4),5),((12,6),8),[0,6,5,5,5]),
     (((12,6),8),((11,8),1),[1,9,8,8,8]),(((11,8),1),((17,2),3),[7,5,2,1,1]),
     (((17,2),3),((11,7),7),[9,2,3,3,3]),(((11,7),7),((12,5),6),[0,7,7,7,7]),
     (((12,5),6),((14,3),3),[3,5,6,6,6]),(((14,3),3),((13,4),9),[5,3,3,3,3]),
     (((13,4),9),((10,8),7),[7,9,9,9,9]),(((10,8),7),((17,1),8),[6,5,7,7,7]),
     (((17,1),8),((10,7),4),[2,9,8,8,8]),(((10,7),4),((17,0),9),[0,8,4,4,4]),
     (((17,0),9),((13,3),5),[5,9,9,9,9]),(((13,3),5),((16,2),0),[0,4,5,5,5]),
     (((16,2),0),((12,4),6),[2,0,0,0,0]),(((12,4),6),((15,2),1),[1,5,6,6,6]),
     (((15,2),1),((9,8),5),[5,9,0,1,1]),(((9,8),5),((12,3),1),[1,5,5,5,5]),
     (((12,3),1),((9,7),0),[6,3,1,1,1]),(((9,7),0),((11,6),6),[2,0,0,0,0]),
     (((11,6),6),((16,1),8),[8,6,6,6,6]),(((16,1),8),((16,0),9),[4,8,8,8,8]),
     (((16,0),9),((11,5),4),[6,9,9,9,9]),(((11,5),4),((15,1),6),[6,4,4,4,4]),
     (((15,1),6),((15,0),7),[2,6,6,6,6]),(((15,0),7),((14,2),1),[9,5,7,7,7]),
     (((14,2),1),((10,6),4),[8,0,1,1,1]),(((10,6),4),((10,5),0),[8,4,4,4,4]),
     (((10,5),0),((11,4),3),[1,0,0,0,0]),(((11,4),3),((13,2),1),[7,2,3,3,3]),
     (((13,2),1),((14,1),7),[3,1,1,1,1]),(((14,1),7),((14,0),1),[3,7,7,7,7]),
     (((14,0),1),((9,6),4),[2,9,0,1,1]),(((9,6),4),((11,3),2),[2,4,4,4,4]),
     (((11,3),2),((8,8),7),[7,2,2,2,2]),(((8,8),7),((9,5),6),[2,0,8,7,7]),
     (((9,5),6),((12,2),4),[0,6,6,6,6]),(((12,2),4),((10,4),1),[3,4,4,4,4]),
     (((10,4),1),((8,7),3),[3,9,0,1,1]),(((8,7),3),((13,1),2),[4,3,3,3,3]),
     (((13,1),2),((13,0),6),[0,2,2,2,2]),(((13,0),6),((7,7),8),[0,8,6,6,6]),
     (((7,7),8),((10,3),1),[1,9,8,8,8]),(((10,3),1),((12,1),9),[1,1,1,1,1]),
     (((12,1),9),((9,4),6),[0,9,9,9,9]),(((9,4),6),((12,0),1),[5,6,6,6,6]),
     (((12,0),1),((9,3),6),[6,2,1,1,1]),(((9,3),6),((8,6),9),[9,7,6,6,6]),
     (((8,6),9),((11,2),8),[6,9,9,9,9]),(((11,2),8),((7,6),5),[7,6,8,8,8]),
     (((7,6),5),((8,5),7),[7,3,5,5,5]),(((8,5),7),((7,5),2),[6,0,8,7,7]),
     (((7,5),2),((10,2),3),[5,2,2,2,2]),(((10,2),3),((11,1),7),[3,3,3,3,3]),
     (((11,1),7),((11,0),0),[7,7,7,7,7]),(((11,0),0),((8,4),6),[6,0,0,0,0]),
     (((8,4),6),((7,4),9),[5,5,6,6,6]),(((7,4),9),((10,1),5),[9,9,9,9,9]),
     (((10,1),5),((9,2),3),[7,7,5,5,5]),(((9,2),3),((8,3),2),[2,2,3,3,3]),
     (((8,3),2),((10,0),0),[3,2,2,2,2]),(((10,0),0),((6,6),0),[8,0,0,0,0]),
     (((6,6),0),((7,3),7),[7,1,0,0,0]),(((7,3),7),((6,5),4),[6,5,7,7,7]),
     (((6,5),4),((5,5),6),[8,5,4,4,4]),(((5,5),6),((9,1),5),[3,6,6,6,6]),
     (((9,1),5),((9,0),0),[1,6,5,5,5]),(((9,0),0),((6,4),9),[7,0,0,0,0]),
     (((6,4),9),((5,4),3),[9,8,9,9,9]),(((5,4),3),((6,3),9),[9,1,3,3,3]),
     (((6,3),9),((8,2),4),[4,8,9,9,9]),(((8,2),4),((5,3),2),[2,6,4,4,4]),
     (((5,3),2),((7,2),1),[7,4,2,2,2]),(((7,2),1),((4,4),1),[3,1,1,1,1]),
     (((4,4),1),((8,1),3),[3,1,1,1,1]),(((8,1),3),((8,0),4),[9,2,3,3,3]),
     (((8,0),4),((7,1),8),[0,4,4,4,4]),(((7,1),8),((4,3),2),[2,8,8,8,8]),
     (((4,3),2),((7,0),4),[8,2,2,2,2]),(((7,0),4),((3,3),9),[9,4,4,4,4]),
     (((3,3),9),((6,2),3),[1,8,9,9,9]),(((6,2),3),((5,2),2),[8,5,3,3,3]),
     (((5,2),2),((6,1),8),[4,2,2,2,2]),(((6,1),8),((6,0),2),[4,8,8,8,8]),
     (((6,0),2),((5,1),6),[8,1,2,2,2]),(((5,1),6),((5,0),8),[2,7,6,6,6]),
     (((5,0),8),((4,2),5),[9,7,8,8,8]),(((4,2),5),((3,2),1),[1,7,5,5,5]),
     (((3,2),1),((4,1),4),[2,1,1,1,1]),(((4,1),4),((4,0),1),[2,4,4,4,4]),
     (((4,0),1),((3,1),8),[8,0,1,1,1]),(((3,1),8),((3,0),7),[2,9,8,8,8]),
     (((3,0),7),((2,2),6),[8,8,7,7,7]),(((2,2),6),((2,1),5),[3,6,6,6,6]),
     (((2,1),5),((2,0),0),[1,6,5,5,5]),(((2,0),0),((1,1),2),[0,0,0,0,0]),
     (((1,1),2),((1,0),4),[1,2,2,2,2]),(((1,0),4),((0,0),0),[5,4,4,4,4])] ?_
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma stored290 :
    let b : List ℤ := [12,-6,-14,7,1,-3,-12,-1,4,14]
    let lo : ℕ := 2
    let hi : ℕ := 9
    let G := fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))
    let m : ℤ := 9
    ∀ q p : ℕ → ℤ, (∀ w r : ℕ → ℤ, G w r →
        5 ≤ ∑ j ∈ Finset.range 10, (w j * q j + r j * p j)) →
      ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 → ((Nat.digits 10 v).count d : ℤ) =
        b.getD d 0 + ∑ j ∈ Finset.range 10, (
          (if j=0 then 180000 else (if 0<d ∧ d≤j then 180000 else 0))*q j +
          (if j=0 then if d=0 then 2 else 0 else if j=1 then (if d=0 then -m else if d=1 then m else 0) else if d=0 then (j:ℤ)-1 else if d=1 then -(j:ℤ) else if d=j then 1 else 0)*p j) := by
  refine pipeline 15 5 9
    (let lo : ℕ := 2
     let hi : ℕ := 9
     fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))) [-8,3,-2,8,-8,-5,7,7,6,4,4,-1,-8,4,13] [12,-6,-14,7,1,-3,-12,-1,4,14]
    [[0,0,0,0,0,0,0,0,0,0],
     [30966,32303,-12289,-30078,-18344,-31431,10418,9794,32478,44590],
     [76946,19950,9889,18712,27918,18404,36199,45765,57446,69642],
     [152070,14656,13087,26848,52738,33578,60419,61301,113922,136018],
     [166232,26126,39544,55466,55722,39604,74056,79432,127384,150866],
     [279518,43076,66435,101180,136022,147178,191751,188113,232714,262902],
     [340006,29838,58922,92078,135182,125659,186046,179077,247560,280992],
     [341680,31504,67842,101601,137129,147573,208997,192319,279620,308707],
     [465696,64571,105289,163223,228009,248437,320927,318980,379094,426411],
     [613178,75122,123463,195569,249991,291901,372788,391332,462578,521957],
     [652814,89657,147057,231741,314939,346230,444827,441037,522074,577979],
     [654062,86273,152203,227102,314948,342115,445344,445004,511758,570302],
     [837408,102922,179912,267393,359629,419949,521097,539073,634408,740071],
     [891206,113312,194483,284038,374536,450224,538473,583039,707946,787076],
     [900000,90000,180000,270000,360000,450000,540000,630000,720000,810000]]
    [[0,0,0,0,0,0,0,0,0,0],
     [8,-4,6,3,2,9,-5,1,-4,2],
     [6,1,-1,1,-10,-3,2,7,-3,-10],
     [1,-1,-1,-2,-3,1,-2,1,-1,2],
     [0,-1,-1,-3,-2,2,-4,-2,-1,5],
     [-3,0,-1,-3,2,2,-6,-12,2,10],
     [-6,1,-5,-6,-1,-3,0,2,0,4],
     [-3,2,-5,-5,-6,-4,-1,-1,0,1],
     [2,1,-2,-3,-6,-1,-1,7,-5,-4],
     [4,-3,0,-1,-4,3,-3,-1,0,4],
     [7,-1,1,1,-6,1,0,7,-4,-6],
     [9,-2,1,2,-9,1,-1,1,-1,-4],
     [7,-2,1,1,-6,2,-2,0,-1,-1],
     [3,-1,0,-2,-2,2,-1,9,-5,-2],
     [1,0,0,0,0,0,0,0,0,0]]
    37
    [(((14,14),5),((14,13),6),[8,7,5,5,5]),(((14,13),6),((13,13),2),[0,7,6,6,6]),
     (((13,13),2),((14,12),9),[5,7,1,2,2]),(((14,12),9),((13,12),7),[5,8,9,9,9]),
     (((13,12),7),((12,12),9),[1,9,7,7,7]),(((12,12),9),((14,11),2),[4,9,9,9,9]),
     (((14,11),2),((14,10),3),[5,4,2,2,2]),(((14,10),3),((13,11),5),[1,3,3,3,3]),
     (((13,11),5),((13,10),6),[2,6,5,5,5]),(((13,10),6),((14,9),7),[9,8,6,6,6]),
     (((14,9),7),((13,9),8),[4,8,7,7,7]),(((13,9),8),((12,11),4),[2,9,8,8,8]),
     (((12,11),4),((12,10),2),[0,3,4,4,4]),(((12,10),2),((12,9),0),[8,0,2,2,2]),
     (((12,9),0),((14,8),6),[4,3,0,0,0]),(((14,8),6),((13,8),3),[7,7,6,6,6]),
     (((13,8),3),((11,11),5),[3,3,3,3,3]),(((11,11),5),((11,10),7),[3,5,5,5,5]),
     (((11,10),7),((10,10),3),[1,8,7,7,7]),(((10,10),3),((12,8),9),[1,1,3,3,3]),
     (((12,8),9),((11,9),2),[8,9,9,9,9]),(((11,9),2),((10,9),3),[9,2,2,2,2]),
     (((10,9),3),((14,7),7),[3,7,3,3,3]),(((14,7),7),((14,6),2),[8,1,8,7,7]),
     (((14,6),2),((13,7),6),[4,3,2,2,2]),(((13,7),6),((13,6),1),[9,7,6,6,6]),
     (((13,6),1),((9,9),6),[4,1,1,1,1]),(((9,9),6),((14,5),7),[7,3,6,6,6]),
     (((14,5),7),((12,7),8),[2,5,7,7,7]),(((12,7),8),((12,6),9),[3,6,8,8,8]),
     (((12,6),9),((13,5),1),[1,9,9,9,9]),(((13,5),1),((11,8),4),[8,0,1,1,1]),
     (((11,8),4),((10,8),1),[5,5,4,4,4]),(((10,8),1),((12,5),8),[8,2,1,1,1]),
     (((12,5),8),((9,8),5),[9,9,8,8,8]),(((9,8),5),((14,4),3),[9,0,5,5,5]),
     (((14,4),3),((13,4),1),[9,1,3,3,3]),(((13,4),1),((14,3),3),[7,5,1,1,1]),
     (((14,3),3),((13,3),5),[7,4,3,3,3]),(((13,3),5),((12,4),9),[3,8,5,5,5]),
     (((12,4),9),((11,7),8),[6,9,9,9,9]),(((11,7),8),((10,7),3),[1,0,9,8,8]),
     (((10,7),3),((11,6),2),[0,3,3,3,3]),(((11,6),2),((10,6),6),[4,3,2,2,2]),
     (((10,6),6),((12,3),2),[8,3,6,6,6]),(((12,3),2),((14,2),6),[0,1,2,2,2]),
     (((14,2),6),((13,2),1),[3,6,6,6,6]),(((13,2),1),((9,7),5),[3,2,1,1,1]),
     (((9,7),5),((9,6),0),[8,6,5,5,5]),(((9,6),0),((11,5),2),[2,0,0,0,0]),
     (((11,5),2),((10,5),3),[3,1,2,2,2]),(((10,5),3),((8,8),3),[1,4,3,3,3]),
     (((8,8),3),((14,1),6),[0,5,3,3,3]),(((14,1),6),((13,1),0),[2,7,6,6,6]),
     (((13,1),0),((12,2),1),[7,0,0,0,0]),(((12,2),1),((14,0),2),[9,6,0,1,1]),
     (((14,0),2),((9,5),3),[3,1,2,2,2]),(((9,5),3),((13,0),4),[0,2,3,3,3]),
     (((13,0),4),((12,1),7),[3,3,4,4,4]),(((12,1),7),((12,0),5),[3,0,8,7,7]),
     (((12,0),5),((11,4),1),[9,5,5,5,5]),(((11,4),1),((10,4),8),[6,9,0,1,1]),
     (((10,4),8),((8,7),5),[7,0,9,8,8]),(((8,7),5),((11,3),0),[2,5,5,5,5]),
     (((11,3),0),((8,6),6),[8,1,0,0,0]),(((8,6),6),((10,3),8),[0,8,6,6,6]),
     (((10,3),8),((9,4),6),[4,7,8,8,8]),(((9,4),6),((9,3),8),[0,8,6,6,6]),
     (((9,3),8),((8,5),5),[5,7,8,8,8]),(((8,5),5),((11,2),4),[6,5,5,5,5]),
     (((11,2),4),((10,2),8),[0,4,4,4,4]),(((10,2),8),((9,2),3),[5,8,8,8,8]),
     (((9,2),3),((11,1),0),[2,3,3,3,3]),(((11,1),0),((10,1),3),[5,0,0,0,0]),
     (((10,1),3),((7,7),2),[4,4,3,3,3]),(((7,7),2),((7,6),0),[4,4,2,2,2]),
     (((7,6),0),((6,6),8),[0,1,0,0,0]),(((6,6),8),((11,0),1),[2,9,8,8,8]),
     (((11,0),1),((10,0),2),[8,9,0,1,1]),(((10,0),2),((9,1),5),[7,2,2,2,2]),
     (((9,1),5),((8,4),2),[4,3,5,5,5]),(((8,4),2),((7,5),6),[6,0,2,2,2]),
     (((7,5),6),((6,5),1),[1,5,6,6,6]),(((6,5),1),((8,3),4),[2,3,1,1,1]),
     (((8,3),4),((9,0),5),[1,3,4,4,4]),(((9,0),5),((5,5),1),[1,6,5,5,5]),
     (((5,5),1),((8,2),7),[5,0,1,1,1]),(((8,2),7),((7,4),8),[2,5,7,7,7]),
     (((7,4),8),((6,4),0),[4,6,8,8,8]),(((6,4),0),((8,1),0),[8,0,0,0,0]),
     (((8,1),0),((7,3),8),[4,2,0,0,0]),(((7,3),8),((6,3),7),[3,1,9,8,8]),
     (((6,3),7),((8,0),4),[8,5,7,7,7]),(((8,0),4),((5,4),2),[2,6,4,4,4]),
     (((5,4),2),((5,3),4),[4,0,2,2,2]),(((5,3),4),((7,2),2),[8,3,4,4,4]),
     (((7,2),2),((6,2),0),[6,1,2,2,2]),(((6,2),0),((7,1),3),[9,0,0,0,0]),
     (((7,1),3),((6,1),6),[2,4,3,3,3]),(((6,1),6),((5,2),1),[1,7,6,6,6]),
     (((5,2),1),((7,0),5),[8,8,0,1,1]),(((7,0),5),((6,0),0),[3,3,5,5,5]),
     (((6,0),0),((4,4),2),[4,1,0,0,0]),(((4,4),2),((4,3),7),[3,9,1,2,2]),
     (((4,3),7),((5,1),1),[1,7,7,7,7]),(((5,1),1),((3,3),3),[5,2,1,1,1]),
     (((3,3),3),((5,0),4),[9,4,3,3,3]),(((5,0),4),((4,2),5),[1,5,4,4,4]),
     (((4,2),5),((3,2),4),[8,4,5,5,5]),(((3,2),4),((4,1),7),[3,3,4,4,4]),
     (((4,1),7),((3,1),4),[8,8,7,7,7]),(((3,1),4),((4,0),2),[0,7,4,4,4]),
     (((4,0),2),((2,2),1),[3,2,2,2,2]),(((2,2),1),((3,0),3),[5,8,0,1,1]),
     (((3,0),3),((2,1),6),[0,3,3,3,3]),(((2,1),6),((2,0),1),[3,7,6,6,6]),
     (((2,0),1),((1,1),1),[3,1,1,1,1]),(((1,1),1),((1,0),4),[1,0,1,1,1]),
     (((1,0),4),((0,0),0),[6,5,4,4,4])] ?_
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma stored291 :
    let b : List ℤ := [12,-8,-14,10,1,-2,-14,-2,6,14]
    let lo : ℕ := 2
    let hi : ℕ := 9
    let G := fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))
    let m : ℤ := 9
    ∀ q p : ℕ → ℤ, (∀ w r : ℕ → ℤ, G w r →
        5 ≤ ∑ j ∈ Finset.range 10, (w j * q j + r j * p j)) →
      ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 → ((Nat.digits 10 v).count d : ℤ) =
        b.getD d 0 + ∑ j ∈ Finset.range 10, (
          (if j=0 then 180000 else (if 0<d ∧ d≤j then 180000 else 0))*q j +
          (if j=0 then if d=0 then 2 else 0 else if j=1 then (if d=0 then -m else if d=1 then m else 0) else if d=0 then (j:ℤ)-1 else if d=1 then -(j:ℤ) else if d=j then 1 else 0)*p j) := by
  refine pipeline 15 5 9
    (let lo : ℕ := 2
     let hi : ℕ := 9
     fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))) [-8,3,-2,8,-8,-5,7,7,6,4,4,-1,-8,4,49] [12,-8,-14,10,1,-2,-14,-2,6,14]
    [[0,0,0,0,0,0,0,0,0,0],
     [30966,32303,-12289,-30078,-18344,-31431,10418,9794,32478,44590],
     [76946,19950,9889,18712,27918,18404,36199,45765,57446,69642],
     [152070,14656,13087,26848,52738,33578,60419,61301,113922,136018],
     [166232,26126,39544,55466,55722,39604,74056,79432,127384,150866],
     [279518,43076,66435,101180,136022,147178,191751,188113,232714,262902],
     [340006,29838,58922,92078,135182,125659,186046,179077,247560,280992],
     [341680,31504,67842,101601,137129,147573,208997,192319,279620,308707],
     [465696,64571,105289,163223,228009,248437,320927,318980,379094,426411],
     [613178,75122,123463,195569,249991,291901,372788,391332,462578,521957],
     [652814,89657,147057,231741,314939,346230,444827,441037,522074,577979],
     [654062,86273,152203,227102,314948,342115,445344,445004,511758,570302],
     [837408,102922,179912,267393,359629,419949,521097,539073,634408,740071],
     [891206,113312,194483,284038,374536,450224,538473,583039,707946,787076],
     [900000,90000,180000,270000,360000,450000,540000,630000,720000,810000]]
    [[0,0,0,0,0,0,0,0,0,0],
     [8,-4,6,3,2,9,-5,1,-4,2],
     [6,1,-1,1,-10,-3,2,7,-3,-10],
     [1,-1,-1,-2,-3,1,-2,1,-1,2],
     [0,-1,-1,-3,-2,2,-4,-2,-1,5],
     [-3,0,-1,-3,2,2,-6,-12,2,10],
     [-6,1,-5,-6,-1,-3,0,2,0,4],
     [-3,2,-5,-5,-6,-4,-1,-1,0,1],
     [2,1,-2,-3,-6,-1,-1,7,-5,-4],
     [4,-3,0,-1,-4,3,-3,-1,0,4],
     [7,-1,1,1,-6,1,0,7,-4,-6],
     [9,-2,1,2,-9,1,-1,1,-1,-4],
     [7,-2,1,1,-6,2,-2,0,-1,-1],
     [3,-1,0,-2,-2,2,-1,9,-5,-2],
     [1,0,0,0,0,0,0,0,0,0]]
    533
    [(((14,14),5),((14,13),6),[2,4,6,5,5]),(((14,13),6),((13,13),2),[0,7,6,6,6]),
     (((13,13),2),((14,12),9),[7,4,0,2,2]),(((14,12),9),((13,12),7),[5,8,9,9,9]),
     (((13,12),7),((12,12),9),[1,9,7,7,7]),(((12,12),9),((14,11),2),[8,7,9,9,9]),
     (((14,11),2),((14,10),3),[9,0,3,2,2]),(((14,10),3),((13,11),5),[1,3,3,3,3]),
     (((13,11),5),((13,10),6),[2,6,5,5,5]),(((13,10),6),((14,9),7),[3,5,7,6,6]),
     (((14,9),7),((13,9),8),[4,8,7,7,7]),(((13,9),8),((12,11),4),[2,9,8,8,8]),
     (((12,11),4),((12,10),2),[0,3,4,4,4]),(((12,10),2),((12,9),0),[8,0,2,2,2]),
     (((12,9),0),((14,8),6),[0,3,1,0,0]),(((14,8),6),((13,8),3),[7,7,6,6,6]),
     (((13,8),3),((11,11),5),[3,3,3,3,3]),(((11,11),5),((11,10),7),[3,5,5,5,5]),
     (((11,10),7),((10,10),3),[1,8,7,7,7]),(((10,10),3),((12,8),9),[1,1,3,3,3]),
     (((12,8),9),((11,9),2),[8,9,9,9,9]),(((11,9),2),((10,9),3),[9,2,2,2,2]),
     (((10,9),3),((14,7),7),[5,8,4,3,3]),(((14,7),7),((14,6),2),[0,3,9,7,7]),
     (((14,6),2),((13,7),6),[4,3,2,2,2]),(((13,7),6),((13,6),1),[9,7,6,6,6]),
     (((13,6),1),((9,9),6),[4,1,1,1,1]),(((9,9),6),((14,5),7),[7,5,5,6,6]),
     (((14,5),7),((12,7),8),[2,5,7,7,7]),(((12,7),8),((12,6),9),[3,6,8,8,8]),
     (((12,6),9),((13,5),1),[1,9,9,9,9]),(((13,5),1),((11,8),4),[8,0,1,1,1]),
     (((11,8),4),((10,8),1),[5,5,4,4,4]),(((10,8),1),((12,5),8),[8,2,1,1,1]),
     (((12,5),8),((9,8),5),[9,9,8,8,8]),(((9,8),5),((14,4),3),[1,8,3,5,5]),
     (((14,4),3),((13,4),1),[9,1,3,3,3]),(((13,4),1),((14,3),3),[5,8,2,1,1]),
     (((14,3),3),((13,3),5),[7,4,3,3,3]),(((13,3),5),((12,4),9),[3,8,5,5,5]),
     (((12,4),9),((11,7),8),[6,9,9,9,9]),(((11,7),8),((10,7),3),[1,0,9,8,8]),
     (((10,7),3),((11,6),2),[0,3,3,3,3]),(((11,6),2),((10,6),6),[4,3,2,2,2]),
     (((10,6),6),((12,3),2),[8,3,6,6,6]),(((12,3),2),((14,2),6),[8,7,1,2,2]),
     (((14,2),6),((13,2),1),[3,6,6,6,6]),(((13,2),1),((9,7),5),[3,2,1,1,1]),
     (((9,7),5),((9,6),0),[8,6,5,5,5]),(((9,6),0),((11,5),2),[2,0,0,0,0]),
     (((11,5),2),((10,5),3),[3,1,2,2,2]),(((10,5),3),((8,8),3),[1,4,3,3,3]),
     (((8,8),3),((14,1),6),[8,9,3,3,3]),(((14,1),6),((13,1),0),[2,7,6,6,6]),
     (((13,1),0),((12,2),1),[7,0,0,0,0]),(((12,2),1),((14,0),2),[3,5,9,0,1]),
     (((14,0),2),((9,5),3),[3,1,2,2,2]),(((9,5),3),((13,0),4),[0,2,3,3,3]),
     (((13,0),4),((12,1),7),[3,3,4,4,4]),(((12,1),7),((12,0),5),[3,0,8,7,7]),
     (((12,0),5),((11,4),1),[9,5,5,5,5]),(((11,4),1),((10,4),8),[6,9,0,1,1]),
     (((10,4),8),((8,7),5),[7,0,9,8,8]),(((8,7),5),((11,3),0),[2,5,5,5,5]),
     (((11,3),0),((8,6),6),[8,1,0,0,0]),(((8,6),6),((10,3),8),[0,8,6,6,6]),
     (((10,3),8),((9,4),6),[4,7,8,8,8]),(((9,4),6),((9,3),8),[0,8,6,6,6]),
     (((9,3),8),((8,5),5),[5,7,8,8,8]),(((8,5),5),((11,2),4),[6,5,5,5,5]),
     (((11,2),4),((10,2),8),[0,4,4,4,4]),(((10,2),8),((9,2),3),[5,8,8,8,8]),
     (((9,2),3),((11,1),0),[2,3,3,3,3]),(((11,1),0),((10,1),3),[5,0,0,0,0]),
     (((10,1),3),((7,7),2),[4,4,3,3,3]),(((7,7),2),((7,6),0),[4,4,2,2,2]),
     (((7,6),0),((6,6),8),[0,1,0,0,0]),(((6,6),8),((11,0),1),[2,9,8,8,8]),
     (((11,0),1),((10,0),2),[8,9,0,1,1]),(((10,0),2),((9,1),5),[7,2,2,2,2]),
     (((9,1),5),((8,4),2),[4,3,5,5,5]),(((8,4),2),((7,5),6),[6,0,2,2,2]),
     (((7,5),6),((6,5),1),[1,5,6,6,6]),(((6,5),1),((8,3),4),[2,3,1,1,1]),
     (((8,3),4),((9,0),5),[1,3,4,4,4]),(((9,0),5),((5,5),1),[1,6,5,5,5]),
     (((5,5),1),((8,2),7),[5,0,1,1,1]),(((8,2),7),((7,4),8),[2,5,7,7,7]),
     (((7,4),8),((6,4),0),[4,6,8,8,8]),(((6,4),0),((8,1),0),[8,0,0,0,0]),
     (((8,1),0),((7,3),8),[4,2,0,0,0]),(((7,3),8),((6,3),7),[3,1,9,8,8]),
     (((6,3),7),((8,0),4),[8,5,7,7,7]),(((8,0),4),((5,4),2),[2,6,4,4,4]),
     (((5,4),2),((5,3),4),[4,0,2,2,2]),(((5,3),4),((7,2),2),[8,3,4,4,4]),
     (((7,2),2),((6,2),0),[6,1,2,2,2]),(((6,2),0),((7,1),3),[9,0,0,0,0]),
     (((7,1),3),((6,1),6),[2,4,3,3,3]),(((6,1),6),((5,2),1),[1,7,6,6,6]),
     (((5,2),1),((7,0),5),[8,8,0,1,1]),(((7,0),5),((6,0),0),[3,3,5,5,5]),
     (((6,0),0),((4,4),2),[4,1,0,0,0]),(((4,4),2),((4,3),7),[3,9,1,2,2]),
     (((4,3),7),((5,1),1),[1,7,7,7,7]),(((5,1),1),((3,3),3),[5,2,1,1,1]),
     (((3,3),3),((5,0),4),[9,4,3,3,3]),(((5,0),4),((4,2),5),[1,5,4,4,4]),
     (((4,2),5),((3,2),4),[8,4,5,5,5]),(((3,2),4),((4,1),7),[3,3,4,4,4]),
     (((4,1),7),((3,1),4),[8,8,7,7,7]),(((3,1),4),((4,0),2),[0,7,4,4,4]),
     (((4,0),2),((2,2),1),[3,2,2,2,2]),(((2,2),1),((3,0),3),[5,8,0,1,1]),
     (((3,0),3),((2,1),6),[0,3,3,3,3]),(((2,1),6),((2,0),1),[3,7,6,6,6]),
     (((2,0),1),((1,1),1),[3,1,1,1,1]),(((1,1),1),((1,0),4),[1,0,1,1,1]),
     (((1,0),4),((0,0),0),[6,5,4,4,4])] ?_
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · decide +kernel
    decide +kernel

lemma tenSum (f : ℕ → ℤ) (a : ℤ) (hf : ∀ i < 10, |f i| ≤ a) :
    |∑ i ∈ Finset.range 10, f i| ≤ 10*a := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  simpa using Finset.sum_le_sum (s:=Finset.range 10)
    (fun i hi => hf i (Finset.mem_range.mp hi))

/- Coordinates in the exact image lattice. The modulus is 3 or 9. -/
set_option maxHeartbeats 2000000 in
lemma inverse (y : ℕ → ℤ) (m : ℤ) (hm : m=3 ∨ m=9)
    (hy : ∀ d < 10, |y d| ≤ 2*10^6)
    (hs : 2 ∣ ∑ d ∈ Finset.range 10, y d)
    (ht : m ∣ ∑ d ∈ Finset.range 10, (d:ℤ)*y d) :
    ∃ p : ℕ → ℤ, (∀ i < 10, |p i| ≤ 10^8) ∧ ∀ d : ℕ, d < 10 →
      y d = ∑ j ∈ Finset.range 10,
        (if j=0 then if d=0 then 2 else 0 else if j=1 then (if d=0 then -m else if d=1 then m else 0) else if d=0 then (j:ℤ)-1 else if d=1 then -(j:ℤ) else if d=j then 1 else 0)*p j := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := ht
  have bs := tenSum y _ hy
  have bt : |∑ d ∈ Finset.range 10, (d:ℤ)*y d| ≤ 45*(2*10^6) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have ha : (∑ d ∈ Finset.range 10, (d:ℤ)*(2*10^6)) = 45*(2*10^6) := by
      norm_num [Finset.sum_range_succ]
    rw [← ha]
    apply Finset.sum_le_sum
    intro d hd
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
    exact mul_le_mul_of_nonneg_left (hy d (Finset.mem_range.mp hd)) (Int.natCast_nonneg _)
  rw [hs,abs_le] at bs
  rw [ht,abs_le] at bt
  let p (i : ℕ) := if i=0 then s else if i=1 then t else y i
  refine ⟨p, ?_, ?_⟩
  · intro i hi
    have h := hy i hi
    dsimp only [p]
    rw [abs_le] at h ⊢
    split_ifs <;> rcases hm with rfl|rfl <;> omega
  · intro d hd
    rcases hm with rfl|rfl
    all_goals
      norm_num [Finset.sum_range_succ] at hs ht
      interval_cases d <;> norm_num [p,Finset.sum_range_succ] <;> omega

lemma targetSum (n : ℕ) :
    targetDigits n = ∑ i ∈ Finset.Icc 1 n, (Nat.digits 10 i : Multiset ℕ) := by
  unfold targetDigits
  rw [← Finset.sum_map_toList]
  generalize (Finset.Icc 1 n).toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]; rfl

lemma inventory_digit (n d : ℕ) (hd : d ∈ targetDigits n) : d < 10 := by
  rw [targetSum] at hd
  obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hd
  exact Nat.digits_lt_base (by decide) hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/36a20df7bc4881ff07cd8af10933a8062bf16c71/proofs/oeis-a088628.R1.H1.lean#L21-L51 (via LTS Wiki)
-- The next two lemmas adapt A088628Profile.entries and profile_cols.
lemma positions (l : List ℕ) :
    (l : Multiset ℕ) = ∑ j ∈ Finset.range l.length, ({l.getD j 0} : Multiset ℕ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    change a ::ₘ (l : Multiset ℕ) = _
    rw [ih]
    simp [add_comm]

lemma columns (n : ℕ) :
    targetDigits n =
    ∑ j ∈ Finset.range (Nat.digits 10 n).length,
      ∑ i ∈ Finset.Icc (10^j) n, ({i / 10 ^ j % 10} : Multiset ℕ) := by
  rw [targetSum]
  have eq (j : ℕ) : Finset.Icc (10^j) n =
      (Finset.Icc 1 n).filter (fun i => j < (Nat.digits 10 i).length) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.lt_digits_length_iff (by decide : 1<10)]
    have hp : 0 < 10^j := by positivity
    omega
  simp only [eq, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [positions]
  have hi' := Nat.le_length_digits_le 10 i n (Finset.mem_Icc.mp hi).2
  calc
    _ = ∑ j ∈ Finset.range (Nat.digits 10 i).length, ({i / 10 ^ j % 10} : Multiset ℕ) := by
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.getD_digits _ _ (by decide)]
    _ = _ := by
      have h := Finset.sum_subset (Finset.range_mono hi')
        (f := fun j => if j < (Nat.digits 10 i).length then ({i / 10 ^ j % 10} : Multiset ℕ) else 0)
        (fun j _ hj => if_neg (fun hh => hj (Finset.mem_range.mpr hh)))
      refine Eq.trans ?_ h
      exact Finset.sum_congr rfl fun j hj => (if_pos (Finset.mem_range.mp hj)).symm

lemma occur (n d : ℕ) :
    (targetDigits n).count d =
      ∑ j ∈ Finset.range (Nat.digits 10 n).length,
        ((Finset.Icc (10^j) n).filter (fun i => i/10^j%10=d)).card := by
  rw [columns]
  change Multiset.countAddMonoidHom d _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  simp only [show ∀ x, Multiset.countAddMonoidHom d x = Multiset.count d x from fun _ => rfl,
    Multiset.count_singleton]
  simp only [eq_comm,Finset.sum_boole,Nat.cast_id]

/- At column w, the contribution of numbers w through N-1 is the
linear interpolation of the contributions at multiples of w. -/
lemma integralColumn (f F : ℕ → ℤ) (w N : ℕ) (hw : 0 < w) (hn : w ≤ N)
    (h0 : F 1 = 0) (hstep : ∀ q, 0 < q → F (q+1) = F q + f (q%10)) :
    (∑ i ∈ Finset.Ico w N, f (i/w%10)) =
      ((w:ℤ) - (N%w:ℕ)) * F (N/w) + (N%w:ℕ) * F (N/w+1) := by
  induction N, hn using Nat.le_induction with
  | base => simp [Nat.div_self hw,h0]
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn,ih]
    have hq : 1 ≤ n/w := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hn)
    have hv := hstep (n/w) hq
    by_cases h : w ∣ n+1
    · have he : n%w+1=w := by
        have e := Nat.mod_add_div (n+1) w
        rw [Nat.mod_eq_zero_of_dvd h,Nat.succ_div_of_dvd h,mul_add] at e
        have e' := Nat.mod_add_div n w
        omega
      rw [Nat.succ_div_of_dvd h, Nat.mod_eq_zero_of_dvd h, hv]
      have e : (↑(n%w):ℤ)+1=w := by exact_mod_cast he
      simp only [Nat.cast_zero,sub_zero,zero_mul,add_zero]
      rw [← e]
      ring
    · have he : (n+1)%w = n%w+1 := by
        have e := Nat.mod_add_div (n+1) w
        rw [Nat.succ_div_of_not_dvd h] at e
        have e' := Nat.mod_add_div n w
        omega
      rw [Nat.succ_div_of_not_dvd h,he,hv]
      push_cast
      ring

lemma costStep (U : ℤ) (P : ℕ → ℤ) (h0 : P 0=0) :
    let f := fun i : ℕ => if i=0 then (10*U) + P 9 else P (i-1) - P i
    let F := fun q : ℕ => (10*U)*((q-1)/10:ℕ) - P ((q-1)%10)
    ∀ q, 0 < q → F (q+1) = F q + f (q%10) := by
  dsimp only
  intro q hq
  rw [Nat.add_sub_cancel]
  by_cases h : q%10=0
  · rw [if_pos h, h, h0, show (q-1)%10=9 by omega,
      show q/10=(q-1)/10+1 by omega]
    push_cast
    ring
  · rw [if_neg h, show (q-1)%10=q%10-1 by omega, show q/10=(q-1)/10 by omega]
    ring

lemma columnBound (f F : ℕ → ℤ) (w N : ℕ) (a b : ℤ)
    (hw : 0 < w) (hn : w ≤ N) (h0 : F 1 = 0)
    (hstep : ∀ q, 0 < q → F (q+1) = F q + f (q%10))
    (hb : ∀ q : ℕ, 0 < q → a*q+b ≤ 9*F q) :
    a*N+b*w ≤ 9*(∑ i ∈ Finset.Ico w N, f (i/w%10)) := by
  rw [integralColumn f F w N hw hn h0 hstep]
  have hq : 1 ≤ N/w := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hn)
  have hd : (↑(N%w):ℤ)+(w:ℤ)*(N/w:ℕ)=N := by exact_mod_cast Nat.mod_add_div N w
  have hr : 0 ≤ (w:ℤ)-(N%w:ℕ) := by have he := Nat.mod_lt N hw; omega
  have h1 := mul_le_mul_of_nonneg_left (hb _ hq) hr
  have h2 := mul_le_mul_of_nonneg_left (hb (N/w+1) (by omega)) (Int.natCast_nonneg (N%w))
  rw [Nat.cast_add,Nat.cast_one] at h2
  linear_combination h1 + h2 + (-a)*hd

lemma byPlace (n : ℕ) (f : ℕ → ℤ) :
    (∑ d ∈ Finset.range 10, f d * ((targetDigits n).count d:ℤ)) =
    ∑ j ∈ Finset.range (Nat.digits 10 n).length,
      ∑ i ∈ Finset.Ico (10^j) (n+1), f (i/10^j%10) := by
  simp only [occur, Nat.cast_sum,Finset.mul_sum, Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h (d : ℕ) :
      f d * (((Finset.Icc (10^j) n).filter (fun i => i/10^j%10=d)).card:ℤ) =
      ∑ i ∈ Finset.Icc (10^j) n, if i/10^j%10=d then f d else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Nat.mod_lt (i/10^j) (by decide : 0<10)]

/- For the top column we only have the affine lower bound at the
two consecutive endpoints corresponding to the leading digit of n. -/
lemma topBound (f F : ℕ → ℤ) (w n : ℕ) (a b : ℤ)
    (hw : 0 < w) (hn : w ≤ n) (h0 : F 1 = 0)
    (hstep : ∀ q, 0 < q → F (q+1) = F q + f (q%10))
    (hl : a*(n/w:ℕ)+b ≤ 9*F (n/w))
    (hu : a*((n/w:ℕ)+1)+b ≤ 9*F (n/w+1)) :
    a*((n:ℤ)+1)+b*w ≤ 9*(∑ i ∈ Finset.Ico w (n+1), f (i/w%10)) := by
  rw [Finset.sum_Ico_succ_top hn,integralColumn f F w n hw hn h0 hstep]
  have hq : 1 ≤ n/w := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hn)
  have hd : (↑(n%w):ℤ)+(w:ℤ)*(n/w:ℕ)=n := by exact_mod_cast Nat.mod_add_div n w
  have hr : 0 ≤ (w:ℤ)-(n%w:ℕ)-1 := by have he := Nat.mod_lt n hw; omega
  have h1 := mul_le_mul_of_nonneg_left hl hr
  have h2 := mul_le_mul_of_nonneg_left hu (show (0:ℤ) ≤ (n%w:ℕ)+1 by omega)
  rw [hstep _ hq] at h2 ⊢
  linear_combination h1 + h2 + (-a)*hd

/- Allow a different signed price vector for each exponent and gap.
   Only the bound at the highest decimal place uses a sector restriction. -/
set_option maxHeartbeats 2400000 in
lemma room (P : ℕ → ℤ) (U H : ℤ) (n k lo hi : ℕ)
    (hu : 0 ≤ U) (hh : 0 ≤ H) (hp : P 0 = 0)
    (hb : ∀ j ∈ List.range 10, P j + U*((j:ℤ)+1) ≤ H ∧
      (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*U-200)*((j:ℤ)+1)))
    (hk : (Nat.digits 10 n).length = k+1) (hd : 15 ≤ k)
    (hl : lo < n/10^k) (hr : n/10^k ≤ hi) (hhi : hi < 10) :
    let f := fun i : ℕ => if i=0 then 10*U + P 9 else P (i-1) - P i
    200*((n:ℤ)+1) ≤ ∑ d ∈ Finset.range 10, f d * ((targetDigits n).count d:ℤ) := by
  let f := fun i : ℕ => if i=0 then 10*U + P 9 else P (i-1) - P i
  let F := fun q : ℕ => (10*U)*((q-1)/10:ℕ) - P ((q-1)%10)
  let v := fun j : ℕ => ∑ i ∈ Finset.Ico (10^j) (n+1), f (i/10^j%10)
  have hf : F 1 = 0 := by norm_num [F,hp]
  have ht : 10^k ≤ n := (Nat.lt_digits_length_iff (by decide) n).mp (by omega)
  have hlow (q : ℕ) (hq : 0 < q) : 9*U*q + (-9*H) ≤ 9*F q := by
    have hj := (hb ((q-1)%10) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))).1
    have he : (q:ℤ)=10*(((q-1)/10:ℕ):ℤ)+((q-1)%10:ℕ)+1 := by omega
    dsimp only [F]
    rw [he]
    linarith only [hj]
  have hhigh (q : ℕ) (h1 : lo < q) (h2 : q ≤ hi+1) :
      (-9*(15*U-200))*q + H ≤ 9*F q := by
    have hj := (hb (q-1) (List.mem_range.mpr (by omega))).2 (by omega) (by omega)
    have he : (q:ℤ)=((q-1:ℕ):ℤ)+1 := by omega
    dsimp only [F]
    rw [Nat.div_eq_of_lt (by omega : q-1<10), Nat.mod_eq_of_lt (by omega : q-1<10),
      Nat.cast_zero, mul_zero,he]
    linarith only [hj]
  have htop := topBound f F (10^k) n (-9*(15*U-200)) H (by positivity) ht hf
    (costStep U P hp) (hhigh _ hl (by omega))
    (by simpa only [Nat.cast_add,Nat.cast_one] using hhigh (n/10^k+1) (by omega) (by omega))
  have hsum : ∑ j ∈ Finset.range k, (9*U*((n:ℤ)+1) + (-9*H)*(10:ℤ)^j) ≤
      ∑ j ∈ Finset.range k, 9*v j := by
    apply Finset.sum_le_sum
    intro j hj
    have hjk : 10^j ≤ n := le_trans (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hj).le) ht
    simpa only [v,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using
      columnBound f F (10^j) (n+1) (9*U) (-9*H) (by positivity) (by omega)
        hf (costStep U P hp) hlow
  have geom (m : ℕ) : 9 * (∑ j ∈ Finset.range m, (10:ℤ)^j) + 1 = (10:ℤ)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,pow_succ]
      linarith
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum] at hsum
  simp only [Nat.cast_pow,Nat.cast_ofNat] at htop
  dsimp only
  rw [byPlace, hk, Finset.sum_range_succ]
  change _ ≤ (∑ j ∈ Finset.range k, v j) + v k
  change -9*(15*U-200)*((n:ℤ)+1) + H*(10:ℤ)^k ≤ 9*v k at htop
  have hfix := congrArg ((H:ℤ) * ·) (geom k)
  have hpos := mul_nonneg (show 0 ≤ (k:ℤ)-15 by omega)
    (mul_nonneg hu (show 0 ≤ (n:ℤ)+1 by omega))
  linarith only [htop,hsum,hfix,hh,hpos]

/- Round the ten prefix coordinates, and pay for the correction
   separately on each linear form occurring in the walk. -/
set_option maxHeartbeats 2400000 in
lemma wideGap (n k lo hi : ℕ) (hn : 10^15 ≤ n)
    (hk : (Nat.digits 10 n).length = k+1) (hd : 15 ≤ k)
    (hl : lo < n/10^k) (hr : n/10^k ≤ hi) (hhi : hi < 10)
    (p : ℕ → ℤ) (hbp : ∀ i < 10, |p i| ≤ 10^8) :
    let c := fun d => ((targetDigits n).count d : ℤ)
    let t := fun j => if j=0 then c 0 else c j - c ((j+1)%10)
    let q := fun j => t j / 180000
    let G := fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))
    ∀ w r : ℕ → ℤ, G w r →
       5 ≤ ∑ j ∈ Finset.range 10, (w j * q j + r j * p j) := by
  intro c t q G w r h
  let P := fun j => if j=0 then (0:ℤ) else -10*w j
  let H := (List.range 10).foldl (fun s j => max s (P j + w 0*((j:ℤ)+1))) (0:ℤ)
  obtain ⟨hu,hh,hg⟩ := h
  have hx := room P (w 0) H n k lo hi hu hh (by simp [P])
    (fun i hi => (hg i hi).2.2) hk hd hl hr hhi
  have hcost : 200*((n:ℤ)+1) ≤ 10 * ∑ d ∈ Finset.range 10, w d * t d := by
    apply le_trans hx
    apply le_of_eq
    norm_num [Finset.sum_range_succ,c,t,P]
    ring
  have hterm (i : ℕ) (hi' : i ∈ Finset.range 10) :
      w i*t i ≤ 180000 * (w i*q i + r i*p i) + 180000*(1000000+100*10^8) := by
    obtain ⟨hw,hr',_⟩ := hg i (List.mem_range.mpr (Finset.mem_range.mp hi'))
    have herr : |w i * (t i % 180000)| ≤ 1000000*180000 := by
      rw [abs_mul]
      apply mul_le_mul hw _ (abs_nonneg _) (by decide)
      rw [abs_le]
      omega
    have he : |r i*p i| ≤ 100*10^8 := by
      rw [abs_mul]
      exact mul_le_mul hr' (hbp i (Finset.mem_range.mp hi')) (abs_nonneg _) (by decide)
    have hdiv : t i % 180000 + 180000 * q i = t i := Int.emod_add_mul_ediv _ _
    linarith only [(abs_le.mp herr).2,(abs_le.mp he).1,congrArg (w i * ·) hdiv]
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at hs
  have hn' : (10:ℤ)^15 ≤ (n:ℤ) := by exact_mod_cast hn
  norm_num at hs hn'
  linarith only [hs,hcost,hn']

set_option maxHeartbeats 6000000 in
lemma weighted (m : ℤ) (b : List ℤ) (n k lo hi : ℕ) (hm : m=3 ∨ m=9)
    (hn : 10^15 ≤ n)
    (hk : (Nat.digits 10 n).length = k+1) (hd : 15 ≤ k)
    (hl : lo < n/10^k) (hr : n/10^k ≤ hi) (hhi : hi < 10)
    (hcert : ∀ j ∈ List.range 10, |b.getD j 0| ≤ 100)
    (hs : 2 ∣ (∑ d ∈ Finset.range 10, ((targetDigits n).count d:ℤ)) -
      ∑ d ∈ Finset.range 10, b.getD d 0)
    (ht : m ∣ (∑ d ∈ Finset.range 10, (d:ℤ)*((targetDigits n).count d:ℤ)) -
      ∑ d ∈ Finset.range 10, (d:ℤ)*b.getD d 0)
    (pipe :
    let G := fun (w r : ℕ → ℤ) =>
      let P := fun j => if j=0 then (0:ℤ) else -10*w j
      let H := (List.range 10).foldl (fun t j => max t (P j + w 0*((j:ℤ)+1))) (0:ℤ)
      0 ≤ w 0 ∧ 0 ≤ H ∧ ∀ j ∈ List.range 10,
        |w j| ≤ 1000000 ∧ |r j| ≤ 100 ∧ P j + w 0*((j:ℤ)+1) ≤ H ∧
        (lo ≤ j → j ≤ hi → 9*P j + H ≤ 9*(15*w 0-200)*((j:ℤ)+1))
    ∀ q p : ℕ → ℤ, (∀ w r : ℕ → ℤ, G w r →
        5 ≤ ∑ j ∈ Finset.range 10, (w j * q j + r j * p j)) →
      ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 → ((Nat.digits 10 v).count d : ℤ) =
        b.getD d 0 + ∑ j ∈ Finset.range 10, (
          (if j=0 then 180000 else (if 0<d ∧ d≤j then 180000 else 0))*q j +
          (if j=0 then if d=0 then 2 else 0 else if j=1 then (if d=0 then -m else if d=1 then m else 0) else if d=0 then (j:ℤ)-1 else if d=1 then -(j:ℤ) else if d=j then 1 else 0)*p j)) :
    ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 →
       ((Nat.digits 10 v).count d : ℤ) = ((targetDigits n).count d : ℤ) := by
  let c := fun d => ((targetDigits n).count d:ℤ)
  let t := fun j => if j=0 then c 0 else c j - c ((j+1)%10)
  let q := fun j => t j / 180000
  let J := fun (d j : ℕ) => if j=0 then (180000:ℤ) else (if 0<d ∧ d≤j then 180000 else 0)
  let f := fun (d : ℕ) => ∑ j ∈ Finset.range 10, J d j*q j
  let y := fun d => c d - b.getD d 0 - f d
  have hf (d : ℕ) : 18 ∣ f d := by
    apply Finset.dvd_sum
    intro j hj
    apply dvd_mul_of_dvd_left
    dsimp only [J]
    split_ifs <;> decide
  have hy (d : ℕ) (hd : d<10) : |y d| ≤ 2*10^6 := by
    have hrem : 0 ≤ c d - f d ∧ c d - f d ≤ 1800000 := by
      interval_cases d <;> norm_num [f,J,q,t,Finset.sum_range_succ] <;> omega
    have hbd := hcert d (List.mem_range.mpr hd)
    dsimp only [y]
    rw [abs_le] at hbd ⊢
    omega
  have es : 2 ∣ ∑ d ∈ Finset.range 10, y d := by
    simp only [y, Finset.sum_sub_distrib]
    exact dvd_sub hs (Finset.dvd_sum fun d _ => dvd_trans (by decide : (2:ℤ) ∣ 18) (hf d))
  have et : m ∣ ∑ d ∈ Finset.range 10, (d:ℤ)*y d := by
    have hfac : m ∣ 18 := by rcases hm with rfl|rfl <;> decide
    simp only [y,mul_sub,Finset.sum_sub_distrib]
    apply dvd_sub ht
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (dvd_trans hfac (hf i)) _
  obtain ⟨p,bp,hyp⟩ := inverse y m hm hy es et
  obtain ⟨v,hv,ev⟩ := pipe q p (wideGap n k lo hi hn hk hd hl hr hhi p bp)
  refine ⟨v,hv,?_⟩
  intro d hd
  rw [ev d hd,Finset.sum_add_distrib,← hyp d hd]
  change b.getD d 0 + (f d + y d) = c d
  dsimp only [y]
  ring

lemma moment (n : ℕ) :
    (∑ d ∈ Finset.range 10, (d:ℤ)*((targetDigits n).count d:ℤ)) = ((targetDigits n).sum:ℤ) := by
  have h : (targetDigits n).sum =
      ∑ d ∈ Finset.range 10, d*(targetDigits n).count d := by
    rw [Finset.sum_multiset_count]
    simp only [smul_eq_mul, mul_comm]
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      exact Finset.mem_range.mpr (inventory_digit n d (Multiset.mem_toFinset.mp hd))
    · intro d _ hd
      simp only [Multiset.mem_toFinset] at hd
      simp [Multiset.count_eq_zero.mpr hd]
  rw [h]
  push_cast
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/36a20df7bc4881ff07cd8af10933a8062bf16c71/proofs/oeis-a088628.R1.H1.lean#L164-L188 (via LTS Wiki)
-- Adapted to modulus nine and all residue classes.
lemma targetMod (n : ℕ) :
    ((targetDigits n).sum:ℤ)%3 = 0 ∨ ((targetDigits n).sum:ℤ)%9 = 1 := by
  have hs : (∑ i ∈ Finset.Icc 1 n, i) = ∑ i ∈ Finset.range (n + 1), i := by
    apply Finset.sum_subset
    · intro i hi
      have hh := (Finset.mem_Icc.mp hi).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hh)
    · intro i hi hnot
      simp only [Finset.mem_range, Finset.mem_Icc] at hi hnot
      omega
  have htwo : (∑ i ∈ Finset.Icc 1 n, i) * 2 = (n + 1) * n := by
    rw [hs, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have hv : (targetDigits n).sum % 9 = (∑ i ∈ Finset.Icc 1 n, i) % 9 := by
    have h := Nat.ModEq.sum (s := Finset.Icc 1 n)
      (fun i _ => (Nat.modEq_digits_sum 9 10 (by decide) i).symm)
    change Multiset.sumAddMonoidHom (targetDigits n) % 9 = _
    rw [targetSum,map_sum]
    exact h
  have hn : ((n+1)*n)%9 = (((n%9)+1)*(n%9))%9 := by
    simp [Nat.mul_mod, Nat.add_mod]
  have hsmall : ∀ j : ℕ, j < 9 → ((j+1)*j)%9=2 ∨ ((j+1)*j)%9%3=0 := by
    intro j hj
    interval_cases j <;> decide
  have hr := hsmall (n%9) (Nat.mod_lt _ (by decide))
  omega

lemma eq_of_counts (n v : ℕ)
    (h : ∀ d : ℕ, d < 10 → ((Nat.digits 10 v).count d : ℤ) = ((targetDigits n).count d:ℤ)) :
    (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  apply Multiset.ext.mpr
  intro d
  by_cases hd : d < 10
  · simpa using (Int.ofNat_inj.mp (h d hd))
  · have h1 : d ∉ (Nat.digits 10 v : Multiset ℕ) :=
      fun hm => hd (Nat.digits_lt_base (by decide) hm)
    have h2 : d ∉ targetDigits n := fun hm => hd (inventory_digit n _ hm)
    rw [Multiset.count_eq_zero.mpr h1,Multiset.count_eq_zero.mpr h2]

-- The witness-to-minimum observation appears in @LDJAI's work on this problem.
lemma atMinimum (n v : ℕ) (hv : IsTriangular v)
    (he : (Nat.digits 10 v : Multiset ℕ) = targetDigits n) :
    (Nat.digits 10 (a n) : Multiset ℕ) = targetDigits n := by
  let S := {w : ℕ | IsTriangular w ∧ targetDigits n ≤ (Nat.digits 10 w : Multiset ℕ)}
  have hm : v ∈ S := ⟨hv,he.ge⟩
  have hmin : a n ∈ S := Nat.sInf_mem (show S.Nonempty from ⟨v,hm⟩)
  have hle : a n ≤ v := Nat.sInf_le hm
  symm
  apply Multiset.eq_of_le_of_card_le hmin.2
  rw [← he]
  exact Nat.le_length_digits_le 10 (a n) v hle

set_option maxHeartbeats 6000000 in
theorem lowerTail (n : ℕ) (hn : 10^15 ≤ n) :
    (Nat.digits 10 (a n) : Multiset ℕ) = targetDigits n := by
  let k := (Nat.digits 10 n).length - 1
  have hd : 15 < (Nat.digits 10 n).length := (Nat.lt_digits_length_iff (by decide) n).mpr hn
  have hk : (Nat.digits 10 n).length = k+1 := by dsimp [k]; omega
  let c := fun d => ((targetDigits n).count d:ℤ)
  have hm : (∑ d ∈ Finset.range 10, (d:ℤ)*c d)%3 = 0 ∨
      (∑ d ∈ Finset.range 10, (d:ℤ)*c d)%9 = 1 := by
    dsimp only [c]
    rw [moment]
    exact targetMod n
  suffices hx : ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 → ((Nat.digits 10 v).count d : ℤ) = c d by
    obtain ⟨v,hv,he⟩ := hx
    exact atMinimum n v hv (eq_of_counts n v he)
  have hd' : 15 ≤ k := by omega
  have hw : 0 < 10^k := by positivity
  have hbot : 1 ≤ n/10^k := by
    apply (Nat.le_div_iff_mul_le hw).mpr
    rw [one_mul]
    exact (Nat.lt_digits_length_iff (by decide) n).mp (by omega)
  have htop : n/10^k < 10 := by
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    rw [mul_comm,← pow_succ]
    exact (Nat.digits_length_le_iff (by decide : 1 < 10) n).mp hk.le
  by_cases hsector : n/10^k ≤ 2 <;> rcases hm with ht|ht <;>
    by_cases hp : (∑ d ∈ Finset.range 10, c d)%2=0
  · refine weighted 3 [16,0,-11,-3,-6,-4,-5,-5,10,10] n k 0 2 (by decide) hn hk hd'
      (by omega) (by omega) (by decide) (by decide +kernel) ?_ ?_ stored030
    · have hb : (∑ d ∈ Finset.range 10, ([16,0,-11,-3,-6,-4,-5,-5,10,10] : List ℤ).getD d 0) = 2 := by
        norm_num [Finset.sum_range_succ]
      change 2 ∣ (∑ d ∈ Finset.range 10, c d) - _
      rw [hb]; omega
    · have hb : (∑ d ∈ Finset.range 10, (d:ℤ)*([16,0,-11,-3,-6,-4,-5,-5,10,10] : List ℤ).getD d 0) = 30 := by
        norm_num [Finset.sum_range_succ]
      change 3 ∣ (∑ d ∈ Finset.range 10, (d:ℤ)*c d) - _
      rw [hb]; omega
  · refine weighted 3 [19,0,-10,-6,-6,-1,-7,-4,7,11] n k 0 2 (by decide) hn hk hd'
      (by omega) (by omega) (by decide) (by decide +kernel) ?_ ?_ stored031
    · have hb : (∑ d ∈ Finset.range 10, ([19,0,-10,-6,-6,-1,-7,-4,7,11] : List ℤ).getD d 0) = 3 := by
        norm_num [Finset.sum_range_succ]
      change 2 ∣ (∑ d ∈ Finset.range 10, c d) - _
      rw [hb]; omega
    · have hb : (∑ d ∈ Finset.range 10, (d:ℤ)*([19,0,-10,-6,-6,-1,-7,-4,7,11] : List ℤ).getD d 0) = 18 := by
        norm_num [Finset.sum_range_succ]
      change 3 ∣ (∑ d ∈ Finset.range 10, (d:ℤ)*c d) - _
      rw [hb]; omega
  · refine weighted 9 [7,-3,-14,3,1,-10,-3,10,1,10] n k 0 2 (by decide) hn hk hd'
      (by omega) (by omega) (by decide) (by decide +kernel) ?_ ?_ stored090
    · have hb : (∑ d ∈ Finset.range 10, ([7,-3,-14,3,1,-10,-3,10,1,10] : List ℤ).getD d 0) = 2 := by
        norm_num [Finset.sum_range_succ]
      change 2 ∣ (∑ d ∈ Finset.range 10, c d) - _
      rw [hb]; omega
    · have hb : (∑ d ∈ Finset.range 10, (d:ℤ)*([7,-3,-14,3,1,-10,-3,10,1,10] : List ℤ).getD d 0) = 82 := by
        norm_num [Finset.sum_range_succ]
      change 9 ∣ (∑ d ∈ Finset.range 10, (d:ℤ)*c d) - _
      rw [hb]; omega
  · refine weighted 9 [5,-2,-15,5,1,-9,-4,11,3,8] n k 0 2 (by decide) hn hk hd'
      (by omega) (by omega) (by decide) (by decide +kernel) ?_ ?_ stored091
    · have hb : (∑ d ∈ Finset.range 10, ([5,-2,-15,5,1,-9,-4,11,3,8] : List ℤ).getD d 0) = 3 := by
        norm_num [Finset.sum_range_succ]
      change 2 ∣ (∑ d ∈ Finset.range 10, c d) - _
      rw [hb]; omega
    · have hb : (∑ d ∈ Finset.range 10, (d:ℤ)*([5,-2,-15,5,1,-9,-4,11,3,8] : List ℤ).getD d 0) = 91 := by
        norm_num [Finset.sum_range_succ]
      change 9 ∣ (∑ d ∈ Finset.range 10, (d:ℤ)*c d) - _
      rw [hb]; omega
  · refine weighted 3 [13,-12,9,-8,2,-3,-9,1,0,9] n k 2 9 (by decide) hn hk hd'
      (by omega) (by omega) (by decide) (by decide +kernel) ?_ ?_ stored230
    · have hb : (∑ d ∈ Finset.range 10, ([13,-12,9,-8,2,-3,-9,1,0,9] : List ℤ).getD d 0) = 2 := by
        norm_num [Finset.sum_range_succ]
      change 2 ∣ (∑ d ∈ Finset.range 10, c d) - _
      rw [hb]; omega
    · have hb : (∑ d ∈ Finset.range 10, (d:ℤ)*([13,-12,9,-8,2,-3,-9,1,0,9] : List ℤ).getD d 0) = 9 := by
        norm_num [Finset.sum_range_succ]
      change 3 ∣ (∑ d ∈ Finset.range 10, (d:ℤ)*c d) - _
      rw [hb]; omega
  · refine weighted 3 [18,-14,9,-8,0,-4,-12,2,4,8] n k 2 9 (by decide) hn hk hd'
      (by omega) (by omega) (by decide) (by decide +kernel) ?_ ?_ stored231
    · have hb : (∑ d ∈ Finset.range 10, ([18,-14,9,-8,0,-4,-12,2,4,8] : List ℤ).getD d 0) = 3 := by
        norm_num [Finset.sum_range_succ]
      change 2 ∣ (∑ d ∈ Finset.range 10, c d) - _
      rw [hb]; omega
    · have hb : (∑ d ∈ Finset.range 10, (d:ℤ)*([18,-14,9,-8,0,-4,-12,2,4,8] : List ℤ).getD d 0) = 6 := by
        norm_num [Finset.sum_range_succ]
      change 3 ∣ (∑ d ∈ Finset.range 10, (d:ℤ)*c d) - _
      rw [hb]; omega
  · refine weighted 9 [12,-6,-14,7,1,-3,-12,-1,4,14] n k 2 9 (by decide) hn hk hd'
      (by omega) (by omega) (by decide) (by decide +kernel) ?_ ?_ stored290
    · have hb : (∑ d ∈ Finset.range 10, ([12,-6,-14,7,1,-3,-12,-1,4,14] : List ℤ).getD d 0) = 2 := by
        norm_num [Finset.sum_range_succ]
      change 2 ∣ (∑ d ∈ Finset.range 10, c d) - _
      rw [hb]; omega
    · have hb : (∑ d ∈ Finset.range 10, (d:ℤ)*([12,-6,-14,7,1,-3,-12,-1,4,14] : List ℤ).getD d 0) = 55 := by
        norm_num [Finset.sum_range_succ]
      change 9 ∣ (∑ d ∈ Finset.range 10, (d:ℤ)*c d) - _
      rw [hb]; omega
  · refine weighted 9 [12,-8,-14,10,1,-2,-14,-2,6,14] n k 2 9 (by decide) hn hk hd'
      (by omega) (by omega) (by decide) (by decide +kernel) ?_ ?_ stored291
    · have hb : (∑ d ∈ Finset.range 10, ([12,-8,-14,10,1,-2,-14,-2,6,14] : List ℤ).getD d 0) = 3 := by
        norm_num [Finset.sum_range_succ]
      change 2 ∣ (∑ d ∈ Finset.range 10, c d) - _
      rw [hb]; omega
    · have hb : (∑ d ∈ Finset.range 10, (d:ℤ)*([12,-8,-14,10,1,-2,-14,-2,6,14] : List ℤ).getD d 0) = 64 := by
        norm_num [Finset.sum_range_succ]
      change 9 ∣ (∑ d ∈ Finset.range 10, (d:ℤ)*c d) - _
      rw [hb]; omega

/- A formula for the finite subproblems. The right side only traverses
   the decimal places of n. A zero first occurs in digit block 10. -/
set_option maxHeartbeats 1600000 in
lemma inventory (n d : ℕ) (hd : d < 10) :
    (targetDigits n).count d =
      let e := if d=0 then 10 else d
      ∑ j ∈ Finset.range (Nat.digits 10 n).length,
        let w := 10^j
        let q := (n+1)/w
        let r := (n+1)%w
        (w-r)*((q+9-e)/10) + r*((q+10-e)/10) := by
  let e := if d=0 then 10 else d
  let f : ℕ → ℤ := fun i => if i=d then 1 else 0
  let F : ℕ → ℤ := fun q => ((q+9-e)/10:ℕ)
  have h0 : F 1=0 := by dsimp [F,e]; split <;> omega
  have hstep : ∀ q : ℕ, 0 < q → F (q+1) = F q + f (q%10) := by
    intro q hq
    dsimp only [f,F,e]
    split_ifs <;> omega
  rw [occur]
  apply Finset.sum_congr rfl
  intro j hj
  have hw : 0 < 10^j := by positivity
  have hu : 10^j ≤ n := (Nat.lt_digits_length_iff (by decide) n).mp (Finset.mem_range.mp hj)
  have h := integralColumn f F (10^j) (n+1) hw (by omega) h0 hstep
  have hs : (∑ i ∈ Finset.Ico (10^j) (n+1), f (i/10^j%10)) =
      (((Finset.Icc (10^j) n).filter (fun i => i/10^j%10=d)).card:ℤ) := by
    simp only [f,Finset.Ico_add_one_right_eq_Icc,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [hs] at h
  apply Int.ofNat_inj.mp
  dsimp only
  rw [h]
  dsimp only [F,e]
  rw [Nat.cast_add (R := ℤ) (_*_) (_*_),Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (Nat.mod_lt _ hw).le]

/- Pack the multiplicities of ten digits as base-16384 positions.
   The length bound rules out carries, so this is an exact comparison. -/
lemma asPolynomial (c : ℕ → ℕ) (k : ℕ) :
    Nat.ofDigits 16384 ((List.range k).map c) =
      ∑ d ∈ Finset.range k, c d * 16384^d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,Nat.ofDigits_append,ih,Finset.sum_range_succ]
    simp [mul_comm]

lemma pack (s : Multiset ℕ) (hd : ∀ d ∈ s, d < 10) :
    (s.map (fun d => 16384^d)).sum =
      Nat.ofDigits 16384 ((List.range 10).map (fun d => s.count d)) := by
  rw [asPolynomial, Finset.sum_multiset_map_count]
  simp only [smul_eq_mul]
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (hd i (Multiset.mem_toFinset.mp hi))
  · intro i _ hi
    simp only [Multiset.mem_toFinset] at hi
    simp [Multiset.count_eq_zero.mpr hi]

lemma unpack (s t : Multiset ℕ) (hs : ∀ d ∈ s, d < 10) (ht : ∀ d ∈ t, d < 10)
    (cs : s.card < 16384) (ct : t.card < 16384)
    (h : (s.map (fun d => 16384^d)).sum = (t.map (fun d => 16384^d)).sum) :
    s = t := by
  rw [pack s hs, pack t ht] at h
  have low (u : Multiset ℕ) (hu : u.card < 16384) :
      ∀ x ∈ (List.range 10).map (fun d => u.count d), x < 16384 := by
    intro x hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
    exact lt_of_le_of_lt (Multiset.count_le_card _ _) hu
  have e := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 16384) (by simp)
    (low s cs) (low t ct) h
  apply Multiset.ext.mpr
  intro d
  by_cases hd : d < 10
  · exact List.map_inj_left.mp e d (List.mem_range.mpr hd)
  · rw [Multiset.count_eq_zero.mpr (show d ∉ s from fun hm => hd (hs d hm)),
      Multiset.count_eq_zero.mpr (show d ∉ t from fun hm => hd (ht d hm))]

lemma reread (l : List ℕ) :
    ((List.range l.length).map (fun i => l.getD i 0)) = l := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.length_cons,List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map, Function.comp_def, List.getD_cons_zero,
      List.getD_cons_succ,ih]

lemma directPack (v L : ℕ) (hv : 10^(L-1) ≤ v) (hu : v < 10^L) :
    (Nat.digits 10 v).length = L ∧
    (((Nat.digits 10 v : Multiset ℕ).map (fun d => 16384^d)).sum =
      ((List.range L).map fun j => 16384^(v/10^j%10)).sum) := by
  have hi := (Nat.lt_digits_length_iff (by decide) v).mpr hv
  have lo := (Nat.digits_length_le_iff (by decide : 1<10) v).mpr hu
  have eq : (Nat.digits 10 v).length = L := by omega
  refine ⟨eq,?_⟩
  have hl : (List.range L).map (fun j => v/10^j%10) = Nat.digits 10 v := by
    rw [← eq]
    simpa only [Nat.getD_digits _ _ (by decide : 2 ≤ 10)] using reread (Nat.digits 10 v)
  rw [Multiset.map_coe,Multiset.sum_coe]
  conv_lhs => rw [← hl]
  simp only [List.map_map, Function.comp_def]

lemma targetPack (n : ℕ) :
    ((targetDigits n).map (fun d => 16384^d)).sum =
      ((List.range (n+1)).map fun i => ((Nat.digits 10 i).map fun d => 16384^d).sum).sum := by
  let f (i : ℕ) := ((Nat.digits 10 i).map fun d => 16384^d).sum
  have h (l : List ℕ) : (((l.flatMap (Nat.digits 10)).map fun d => 16384^d).sum) =
      (l.map f).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons,ih]; rfl
  unfold targetDigits
  rw [Multiset.map_coe, Multiset.sum_coe,h,Finset.sum_map_toList]
  have e (k : ℕ) : ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
      simp
  refine Eq.trans ?_ (e (n+1)).symm
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  · intro i hi hnot
    simp only [Finset.mem_range,Finset.mem_Icc] at hi hnot
    have hz : i=0 := by omega
    simp [hz]

lemma targetSmall (n : ℕ) (hn : n ≤ 3500) : (targetDigits n).card < 16384 := by
  rw [targetSum, Multiset.card_sum]
  have hl : (∑ i ∈ Finset.Icc 1 n, (Nat.digits 10 i).length) ≤ ∑ _i ∈ Finset.Icc 1 n, 4 := by
    apply Finset.sum_le_sum
    intro i hi
    exact (Nat.digits_length_le_iff (by decide) i).mpr (by have h := (Finset.mem_Icc.mp hi).2; omega)
  simp only [Finset.sum_const,Nat.card_Icc, Nat.add_sub_cancel,smul_eq_mul] at hl
  simp only [Multiset.coe_card]
  omega

lemma certify (low len : ℕ) (vals : List (ℕ × ℕ × ℕ))
    (hs : vals.map Prod.fst = List.range' low len)
    (hp : ∀ t ∈ vals,
       let n := t.1
       let v := t.2.1 * (t.2.1+1)/2
       let L := t.2.2
       n≤3500 ∧ L<16384 ∧ 10^(L-1) ≤ v ∧ v<10^L ∧
         ((List.range L).map fun j => (16384:ℕ)^(v/10^j%10)).sum =
         ((List.range (n+1)).map fun i => ((Nat.digits 10 i).map fun d => (16384:ℕ)^d).sum).sum)
    (n : ℕ) (hn : low ≤ n) (hu : n < low+len) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  have hm : n ∈ vals.map Prod.fst := by rw [hs,List.mem_range'_1]; exact ⟨hn,hu⟩
  obtain ⟨⟨a,k,L⟩,ht,rfl⟩ := List.mem_map.mp hm
  obtain ⟨ha,hL,hlo,hhi,h⟩ := hp _ ht
  let v := k*(k+1)/2
  obtain ⟨hc,eq⟩ := directPack v L hlo hhi
  refine ⟨v,⟨k,rfl⟩,unpack _ _ ?_ (inventory_digit a) ?_ (targetSmall a ha) ?_⟩
  · intro i hi
    exact Nat.digits_lt_base (by decide) hi
  · rw [Multiset.coe_card,hc]; exact hL
  · exact eq.trans (h.trans (targetPack a).symm)

/- Read sixteen digits of a triangular at a time. Zero padding is
   removed by the final correction 16 - L % 16. -/
lemma toSum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
    simp

lemma whole (v m r : ℕ) :
    ((List.range (r*m)).map fun j => (16384:ℕ)^(v/10^j%10)).sum =
      ((List.range m).map fun j =>
        let u := v/10^(r*j)
        ((List.range r).map fun i => (16384:ℕ)^(u/10^i%10)).sum).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, List.range_add, List.map_append,List.sum_append,ih]
    conv_rhs => rw [List.range_succ (n := m),List.map_append,List.sum_append]
    rw [List.map_singleton,List.sum_singleton,List.map_map]
    apply congrArg (fun s : ℕ => ((List.range m).map fun j =>
        let u := v/10^(r*j)
        ((List.range r).map fun i => (16384:ℕ)^(u/10^i%10)).sum).sum + s)
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,pow_add,Nat.div_div_eq_div_mul]

lemma line16 (u : ℕ) :
    ((List.range 16).map fun i => (16384:ℕ)^(u/10^i%10)).sum =
       (16384:ℕ)^(u/1%10) +
       (16384:ℕ)^(u/10%10) +
       (16384:ℕ)^(u/100%10) +
       (16384:ℕ)^(u/1000%10) +
       (16384:ℕ)^(u/10000%10) +
       (16384:ℕ)^(u/100000%10) +
       (16384:ℕ)^(u/1000000%10) +
       (16384:ℕ)^(u/10000000%10) +
       (16384:ℕ)^(u/100000000%10) +
       (16384:ℕ)^(u/1000000000%10) +
       (16384:ℕ)^(u/10000000000%10) +
       (16384:ℕ)^(u/100000000000%10) +
       (16384:ℕ)^(u/1000000000000%10) +
       (16384:ℕ)^(u/10000000000000%10) +
       (16384:ℕ)^(u/100000000000000%10) +
       (16384:ℕ)^(u/1000000000000000%10) := by
  rw [show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]
  rfl

lemma extend (v L : ℕ) (hu : v < 10^L) :
    ((List.range (L/16+1)).map fun j =>
       let u := v/10^(16*j)
       (16384:ℕ)^(u/1%10) +
       (16384:ℕ)^(u/10%10) +
       (16384:ℕ)^(u/100%10) +
       (16384:ℕ)^(u/1000%10) +
       (16384:ℕ)^(u/10000%10) +
       (16384:ℕ)^(u/100000%10) +
       (16384:ℕ)^(u/1000000%10) +
       (16384:ℕ)^(u/10000000%10) +
       (16384:ℕ)^(u/100000000%10) +
       (16384:ℕ)^(u/1000000000%10) +
       (16384:ℕ)^(u/10000000000%10) +
       (16384:ℕ)^(u/100000000000%10) +
       (16384:ℕ)^(u/1000000000000%10) +
       (16384:ℕ)^(u/10000000000000%10) +
       (16384:ℕ)^(u/100000000000000%10) +
       (16384:ℕ)^(u/1000000000000000%10)).sum =
      ((List.range L).map fun j => (16384:ℕ)^(v/10^j%10)).sum + (16-L%16) := by
  have h := whole v (L/16+1) 16
  simp only [line16] at h
  rw [← h,show 16*(L/16+1) = L+(16-L%16) by omega, List.range_add,
    List.map_append,List.sum_append,List.map_map]
  congr 1
  have he : (fun j : ℕ => (16384:ℕ)^(v/10^j%10)) ∘ (fun x => L+x) =
      (fun _ : ℕ => (1:ℕ)) := by
    funext j
    have hav := Nat.div_eq_of_lt (lt_of_lt_of_le hu
      (Nat.pow_le_pow_right (by decide : 0<10) (Nat.le_add_right L j)))
    simp [hav]
  rw [he,List.map_const',List.sum_replicate,List.length_range,smul_eq_mul,mul_one]

lemma readTarget (n : ℕ) :
    ((targetDigits n).map (fun d => 16384^d)).sum =
      ((List.range 10).map fun d =>
         let e := if d=0 then 10 else d
         16384^d * ((List.range (Nat.digits 10 n).length).map fun j =>
           let w := 10^j
           let q := (n+1)/w
           let r := (n+1)%w
           (w-r)*((q+9-e)/10) + r*((q+10-e)/10)).sum).sum := by
  rw [pack _ (inventory_digit n),asPolynomial,toSum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [inventory n d (Finset.mem_range.mp hd)]
  dsimp only
  rw [toSum,mul_comm]

/- Each code is a base-2^22 expansion with at most 13 entries.
   Each entry denotes a signed coefficient times a power of ten.
   Decode the nonnegative and negative parts separately. Since we
   directly verify the resulting triangular and its entire digit
   inventory, no properties of the search or the coding are needed. -/
set_option maxHeartbeats 4000000 in
lemma later (low len : ℕ) (vals : List (ℕ × ℕ × ℕ))
    (hs : vals.map Prod.fst = List.range' low len)
    (hp : ∀ t ∈ vals,
     let n := t.1
     let code := t.2.1
     let r := 2 * (((List.range 13).map fun j =>
       let w := code / 4194304^j
       if w/2097152%2 = 0 then (w/8192%256)*10^(w%8192) else 0).sum -
       ((List.range 13).map fun j =>
       let w := code / 4194304^j
       if w/2097152%2 = 1 then (w/8192%256)*10^(w%8192) else 0).sum) / 3
     let v := r*(r+1)/2
     let L := t.2.2
     n≤3500 ∧ L<16384 ∧ 10^(L-1) ≤ v ∧ v<10^L ∧
       ((List.range (L/16+1)).map fun j =>
       let u := v/10^(16*j)
       (16384:ℕ)^(u/1%10) +
       (16384:ℕ)^(u/10%10) +
       (16384:ℕ)^(u/100%10) +
       (16384:ℕ)^(u/1000%10) +
       (16384:ℕ)^(u/10000%10) +
       (16384:ℕ)^(u/100000%10) +
       (16384:ℕ)^(u/1000000%10) +
       (16384:ℕ)^(u/10000000%10) +
       (16384:ℕ)^(u/100000000%10) +
       (16384:ℕ)^(u/1000000000%10) +
       (16384:ℕ)^(u/10000000000%10) +
       (16384:ℕ)^(u/100000000000%10) +
       (16384:ℕ)^(u/1000000000000%10) +
       (16384:ℕ)^(u/10000000000000%10) +
       (16384:ℕ)^(u/100000000000000%10) +
       (16384:ℕ)^(u/1000000000000000%10)).sum =
       ((List.range 10).map fun d =>
         let e := if d=0 then 10 else d
         16384^d * ((List.range (Nat.digits 10 n).length).map fun j =>
           let w := 10^j
           let q := (n+1)/w
           let r := (n+1)%w
           (w-r)*((q+9-e)/10) + r*((q+10-e)/10)).sum).sum + (16-L%16))
    (n : ℕ) (hn : low ≤ n) (hu : n < low+len) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  have hm : n ∈ vals.map Prod.fst := by rw [hs,List.mem_range'_1]; exact ⟨hn,hu⟩
  obtain ⟨⟨a,k,L⟩,ht,rfl⟩ := List.mem_map.mp hm
  have h := hp _ ht
  dsimp only [Prod.fst,Prod.snd] at h
  obtain ⟨ha,hL,hlo,hhi,he⟩ := h
  have helper (r : ℕ) (hl : 10^(L-1) ≤ r*(r+1)/2) (hu : r*(r+1)/2 < 10^L)
      (hs : ((List.range L).map fun j => (16384:ℕ)^((r*(r+1)/2)/10^j%10)).sum =
          ((targetDigits a).map (fun d => 16384^d)).sum) :
      ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits a := by
    obtain ⟨hc,eq⟩ := directPack _ _ hl hu
    refine ⟨_,⟨r,rfl⟩,unpack _ _ ?_ (inventory_digit a) ?_ (targetSmall a ha) (eq.trans hs)⟩
    · intro i hi
      exact Nat.digits_lt_base (by decide) hi
    · rw [Multiset.coe_card,hc]; exact hL
  apply helper _ hlo hhi
  apply Nat.add_right_cancel (m := 16-L%16)
  rw [← extend _ _ hhi,readTarget]
  exact he

/- The triangular numbers for 1..29 (apart from 4) are from
   Chai Wah Wu's table https://oeis.org/A069601/b069601.txt .
   For larger inputs these indices were found by a prefix search.
   No minimality properties are needed for the witnesses. -/

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit1 (n : ℕ) (hl : 1 ≤ n) (hu : n < 4) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 1 3 [
      (1,1,1),
      (2,6,2),
      (3,21,3)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit5 (n : ℕ) (hl : 5 ≤ n) (hu : n < 25) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 5 20 [
      (5,221,5),
      (6,686,6),
      (7,2221,7),
      (8,5265,8),
      (9,17532,9),
      (10,144427,11),
      (11,1426281,13),
      (12,14220750,15),
      (13,142207567,17),
      (14,1422067116,19),
      (15,14220498849,21),
      (16,142204862728,23),
      (17,1422048631527,25),
      (18,14220486040770,27),
      (19,142204860078376,29),
      (20,1414999018458573,31),
      (21,14149990184608058,33),
      (22,141499901852503966,35),
      (23,1414999018453351667,37),
      (24,14149990184535339594,39)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit25 (n : ℕ) (hl : 25 ≤ n) (hu : n < 45) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 25 20 [
      (25,141499901845284843412,41),
      (26,1414999018452851397116,43),
      (27,14149990184528223574496,45),
      (28,141499901845275162241867,47),
      (29,1414999018452743261367927,49),
      (30,15628314760857052895031906,51),
      (31,155705633302794238513338376,53),
      (32,1491450516250680856639181477,55),
      (33,14921348539734015758139083208,57),
      (34,163286326507831777010927395972,59),
      (35,2159686144943848599690741750225,61),
      (36,16200205690862145477657109017537,63),
      (37,257733242377156816896319059455824,65),
      (38,2103954430167789128930537543597978,67),
      (39,14982131572719104993785363362402057,69),
      (40,257414926230521182313849603506855612,71),
      (41,1632313832026875480848557299039086822,73),
      (42,25776435832838919629529852296560221312,75),
      (43,149218720101281811070388545118697347818,77),
      (44,2539414547611847648222925085020842613794,79)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit45 (n : ℕ) (hl : 45 ≤ n) (hu : n < 65) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 45 20 [
      (45,20650633953045810608626503797545751575755,81),
      (46,261587933289829793797608725042874658813936,83),
      (47,2104348423305143226699719402327736612386942,85),
      (48,26158487048421635086953494641226442402937698,87),
      (49,163915350984781967945200679046978782291517256,89),
      (50,2117273866754762319844021705652166574052677439,91),
      (51,15584115722179500123287592863088596679658380353,93),
      (52,205642656767565771222312591834553312489783023967,95),
      (53,2984064788979359048001967222288627716783178039487,97),
      (54,21077208170027805284154530727179834905781243011461,99),
      (55,262808848459184993759455527031098305644799628334354,101),
      (56,2114296342720784517714351690886573534105935060980489,103),
      (57,33264254842522217910595514540017271998111196263406196,105),
      (58,322962917826245944796817154976404411120302690014144062,107),
      (59,3231879373722176943913538986559318226634014650171440886,109),
      (60,16859558269018506134613191163296626723567442991308926566,111),
      (61,216067315600538400039303802986342858809744480773163327554,113),
      (62,3533396478017267289278798288768092919707672045689309708122,115),
      (63,25157628871745895369863896041457830773507615373363104490257,117),
      (64,253986744628590546906173132727401794874391218517185097887227,119)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit65 (n : ℕ) (hl : 65 ≤ n) (hu : n < 85) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 65 20 [
      (65,3235563386900079148660629949880521997248910457507199629720083,121),
      (66,28793456014744479305781260896716445080711286418454617165727663,123),
      (67,353313864866256144894485004252999690281281008461429262079660876,125),
      (68,2543283871065765856472928880030964707250810816816406109981145501,127),
      (69,27028189522513772184887938663339452370805685837580430720209957977,129),
      (70,158191759864769653277023026956055353707414045050487388513333723719,131),
      (71,3201700270534755304411544284358079380237395468134674691983800527519,133),
      (72,20852402084869940784811358029924763020531612030219005312441404253579,135),
      (73,174743361734368989313221067340479746407995345223969538488199696055774,137),
      (74,3018725351059454482993938267137712512395378350843378515084384749304604,139),
      (75,37979662305644931936633162329396331700414579317390583762624731975418478,141),
      (76,232985610857161447778522728402693115090130600706343198704276090786612981,143),
      (77,3271624890250329799943242772505880150814201185582411405196644310771244644,145),
      (78,17762391266129492974857619664837673358356082276495002118241564530816491417,147),
      (79,294066038696466090661006336938302900351282304968558122403932624527160805626,149),
      (80,3930016731100853116499967157701618235313934992904035950554418531462765211738,151),
      (81,30744515440885177890836043265159969047393222807363287307517294257156882428967,153),
      (82,221908735977403699042552886060090131302411853996404589923453764205697986520381,155),
      (83,2632628791256898191232125665386319526246454661681899292949257978816131531350399,157),
      (84,17229955155175219518301286415155030390494279179856370164675362174020862295480875,159)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit85 (n : ℕ) (hl : 85 ≤ n) (hu : n < 105) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 85 20 [
      (85,364868941259122044838303101036387288176153849230996964377185421026379964113980172,161),
      (86,3787195386201386750985695358810461516004139786204531333639781107275580879707719459,163),
      (87,32206559477403924162963020301208795377703709916786376370666839479717954059161030989,165),
      (88,219750488890131352613750737310711759787769839936074994371402477422862579746123467823,167),
      (89,3585156534259675449725217631169638475727317027625873483857997789986988252037644887403,169),
      (90,40900281699365869190762576134584750324686736670380677062165450727180086362200972458188,171),
      (91,339492678187670959221119514603154008340638903216598279122941524660415406449678591928013,173),
      (92,2380097608321527150073567226835161548858308984587791144993994759183580079081662300915617,175),
      (93,32106923721790169297534647184345508820300208917892177952172443378635258909463726023753571,177),
      (94,378073607099529161629691492208493725418844835930777862043277362269259171836986477190576069,179),
      (95,2170597031900786762829317281183960078199389797417417712345924366752865307439689046454923818,181),
      (96,34400073176135113687836003727631414817022480453410678430086797444725593901264978986096576189,183),
      (97,197936319632121908446436977058971863153991348378206745444595743581444385593357722361115733917,185),
      (98,2756742021232126894306018575396650574795941111485579960152430703543560537391034471242516924687,187),
      (99,43999675765366694069146503831601473945541052132334878532997190700704101535928657034839013508891,189),
      (100,602803189008855737550508224803774907919496754221284201787803638813493437996379833384026063673112,192),
      (101,33800097577817490134385707358989590667092797933106297243356568420334317949631205540181488227357374,195),
      (102,1043388665233801725178658945525670206742829658914523489234552584621476834729888873360271211089852011,198),
      (103,39708141843030365794325819626636899232074736739232836029383060604329401655610389304912403045216502397,201),
      (104,630534414176922334520891810015965042937669563249779160488754985822764842704744974039585993672179884756,204)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit105 (n : ℕ) (hl : 105 ≤ n) (hu : n < 125) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 105 20 [
      (105,20866489849247272173270196628662465476327384243143965555048671500040687868766393325783413558326117417110,207),
      (106,1392951162907096964933524236580189916238690314867492794502418330937065707782379620515127994282665534928551,210),
      (107,30508269910008330792501154138028728408328952644720652633662047265960966612914136593883050772290802876903949,213),
      (108,1232296848702307630637178436481493397052109951000389629581881664454039916155528174260339828606416624899041306,216),
      (109,25324136297896337914218627999689726862600024111135605490775297624276506947003904383075132376079357679237768149,219),
      (110,530669689377824736924738626023755844185438693163110194453713690535178722893910940906969223966304946636453825978,222),
      (111,24047870573002124438241495265594616159368704719037348292112547780325849437929035003885793185859537687708236297931,225),
      (112,502552508315798418963699615327231912704207085897223975044052489985413193307502542288168677879000096051347376273215,228),
      (113,36725860947574343155873596628748312856666348204198360846396100269195859423535403203935527837779670882776856963214679,231),
      (114,622063901415993333882584634977618260321960698660004214108315840452801382776281799571123186786857809098092645402941618,234),
      (115,15863751823628147755389566883015569962560121111629939839252795822936246156896801518422626062213832895485034187916389910,237),
      (116,568619048779804616879517024235897435948416249214162799461090482833879088194040411101619381551389740920382061261472470028,240),
      (117,17021233286557725139689958859364527853380344513727892634866850099506313575272794027460314714230780949698441031513681324481,243),
      (118,975326218272031399289912900591580608626054149951850379620910957325859945239339646677003370128630988547384094254837907522154,246),
      (119,15627983164286507031539957258544090519181350164365858521784770365430511024502075252465979587732015648622376521835533000837359,249),
      (120,513547935698611120746411747962478637701311655947760463549699629999659481107003981534133991425242658799867018375771186324787790,252),
      (121,15323953961828220617704725637888612191220884803235214006771004610072484209175907716338034349748396736267675385260131529241701690,255),
      (122,1250857107038944075603631124909010843309239034907644293527766708050434515699825465119686507234588106558758505292885327566911335825,258),
      (123,19586281353136590997992515285131851251913586216694355080914227021968327048021167315160722213773571214339578661102544041603018325227,261),
      (124,1349884738150017764554153329698817168027734609006273941824937358046773760632661425432358103618496184639017327074762437164667513772603,264)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit125 (n : ℕ) (hl : 125 ≤ n) (hu : n < 151) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 125 26 [
      (125,19063637398750268676917391999242736760888766142953197182453722388934633426168661676782670719289393883351837624911044586922055532947735,267),
      (126,480024266430587322688694533362187223639873210826863718418894738444670493120429274705320389482204141630501041598699022074615406421408152,270),
      (127,29158621937299369505370907173937617966310279834396229024186167513286214955472213066643410697633388572294878445352484278708945952413745653,273),
      (128,1112959045541311103595600044376990790471548683153789282446585204330011027031235086864242680624629095696868888097000094204840638331219040118,276),
      (129,29185318268318290923668317399007810601875890179942096672999227109058321338162255868401450123266650974927820760897555440931819014822569431151,279),
      (130,764481669383515340567805496574556974600499435590474272120798854204353294780405483347387283750684267847936460707348586237724619207485388840394,282),
      (131,15109667112627670450227323907035651135402424506715577572984650669782413399244082940525374022877008099250968932332999509236800269094304244155690,285),
      (132,917769158571150922318624578534507765971380427170881900138450979396366833887457984265925397641119803844207281834950538675540352452524128514613534,288),
      (133,40294237537447887341708560834187854518414411630456514539656751213869171800090618019864161440097796763681067287860731521821530146570584053113758989,291),
      (134,492059602814898010809292464162807338590612444968000899836305116066772405742459297892719123835470122595555299993239303196258059826858464000857286562,294),
      (135,19105566275497380273264562948618896429866565818184876639297192175056352154990374390301769484663055931948575871948634910552833377815995301217174488787,297),
      (136,471413409043530948585010753663063046458315138962266336440922717924799726022413732850610939702753875380513317290118291318320033299680506407902147111530,300),
      (137,16800495309385000665327853743108929922540363834048204217638951029128108614532309230780758131990291110459738902167368808670359757660988388038219763371119,303),
      (138,475628241615517680364899050835204935502113635504843337995960490523259657459978046783902032977127077617733292329280389151888623439773257213661056230541172,306),
      (139,20575429815539752710568875978490361704743134074150475839439265978859849075696294255682712068818353979286299052035614968471247093727595500839634776890545279,309),
      (140,1106013736956567960446661378312824659122562349252489200666452439603348017256738111907399533822437347931035108513751515544441768921231649422397425263602423913,312),
      (141,21406251976892690548281354530774898024250688892620427260052809775212617403249085115278132675527561679542582460447089246653773117523858803243688608073301229795,315),
      (142,603541599413232113493061347446503292868819445809700863375227226536691047847599120162059179357242829680443475257834657787942845045853004576905820202719714040180,318),
      (143,36989509624035539968939148098711188859538330495107583970357704953529018161989471843664758742079590429438955274035543174052475464092998409688874991887639788668961,321),
      (144,473063240785836395790258313535837950696260951579201897701642036870471868800723164630592520842335159604375369638313234547729677883874307879712661537104224760722687,324),
      (145,28849673937226684777821051352601782567023192942515307871455942841802503952953220023125419370966838217772222109526863636764193084118211187783307800995278581745550265,327),
      (146,514035427051698757369464986514133813517855932008800813259865169334734866555462934088141856505573525381365504885134319342609956260928547471364630732420929464346711650,330),
      (147,35103593591315722105488660618340974077780110224600744088738672923680348802690035823636651345905816660552555049154491734945227593228737568781392601418654800924518360074,333),
      (148,1279933691908660661155526292457218665755836075778677996443742691807401100764191212289748870505741744195290477092985993102712875713393238761021558364460106816904388406638,336),
      (149,17487773908147035535439649492852267208471446203952600283830478865679534512467269679317128796493999524840637187029428672444517776523677145001218407742320191521643830062635,339),
      (150,940755474235279814158753282706942463479471786714214750220436290600425104368666591805251071799455090817535654120584528363253353570021285086661845719998507747488522677272847,342)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit151 (n : ℕ) (hl : 151 ≤ n) (hu : n < 166) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 151 15 [
      (151,15479177892262323316484100359406298667241248896228245019095742119750229492899395993921081993316584360755249223715110048621922283729437928819415907881041809272071831004310556,345),
      (152,791228239929724983376029618407504584349217584527220058062317667856513727284068209584317017273275958589746065536606229050991313476179864030390509330834253994673601810278413440,348),
      (153,14907125421027630914431200879353704998247564851393106065241406235895576685448789994907645094468865548887037942298821633330861968645944647496900275341731845684775818175473471525,351),
      (154,506981645429138070793731418045436917066759665934577094061176009194245359080955996429646443748973298879004993475634643713639910216869287106056498837993520703119973489014435058576,354),
      (155,32035338085346039666237904864960515831346256440026229820747966709535644210334730853678484561861365605190768507092502658240281930301123003618382729186873395581010765636708981762851,357),
      (156,540474628676892420687985450852273484195381785063376564074770451636124663041629256040988617978344312401915158125206145575171354133741650012875932650083262020109684049773341323690743,360),
      (157,16198715575209163549599119213399407410453668441592595209395507258277229445105316487907637589956085464895154354471046663139564364588799070344476938142907122619254675098749453184028230,363),
      (158,719320960318987567626733147614528550230155378575440565658554021950028356805283381600202980867197779482274946869168655715699835900880880011787365509954481654620245158373488080868253462,366),
      (159,24921927478086858915347897770475304386744399574074280556553376491010938252389818322685441648463073133898124375549157115447923399833565160987369658876308135586975870235099370115841606334,369),
      (160,473618878871396251639371810550903360997300144385866510295339635254120173616024774105940710304510865355102532334696392937699810637223203236891453623667864120389799584508940039181194746454,372),
      (161,26188360435668801834577704315499079950983146103499389755523284893638882331477223576993408720576121577398177327905456423973421449014691383957446431909045869879389552510221324932645007157031,375),
      (162,477731119631349557242914481348030082804683762260734119324460543742634221977693505271906443411571710113846564915084182255475187450941574120019903134744806115729643615544328573317463580901961,378),
      (163,17950556046827023324167033467385668931382395863856443770786211477064444525957338216633005168345601407967959090125887230392870687634350780595628270947694558593649342289766864582802131302150019,381),
      (164,928714284875186146860395147413646927066053062914733580802309494792115761144946575773744256919940514994301655891896539099052458554142677159124405034575365148861799466914043051414966360056328487,384),
      (165,15240145022001164156186735654265447975057054805997540219576940528442729809601206840280785742384132088397430141605138969064731417782351705486887863071956525825736746398073579254834870264827810667,387)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit166 (n : ℕ) (hl : 166 ≤ n) (hu : n < 181) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 166 15 [
      (166,484111817912166468345303944861852484631283221082352927918762915784012970059940753651560765540257304571655733758978280890792490355263424211549371323830125498871007827415848846737147653426197783724,390),
      (167,16823359839318312643980208752726322513564569260338777996869738744707717545032528687179326065021776068466350174414123122586937361530862792323853611435480636778344710403782044857080392468057184385990,393),
      (168,472052796129229203455583426093675471964025399637644691744335377178936271096094725764232725250536042241101638670525375710961218319953993538045557608832781224576143510397772081330244814790087144278002,396),
      (169,32376260247654025526018259721639226681941420910642344581585709208445541234790356604247041960144530676773484207601700700385830606058992206713587865262878018499258901111227714240061486552202112135820449,399),
      (170,570526329737994146841194126950767220592136470528767632247786551573864881543555172122353526619466254800250648535669148888297814624430695863833719989040461716453197774840239769504812068980396305298619784,402),
      (171,33229989986554348681649363786621221194586425474813815322875154688587523430102060043180034978855079598467673466043059586103640389934154390101666673116010561645797379811431395284082711558680640672589240136,405),
      (172,508163617639659074858618371131177886541896644793572225275464460255286619320487282681982478441072673886831922887880399745631789639409158689314494962293748872561642987670899540033835777772746599848058207112,408),
      (173,25220675372063734693755575298799276843832182275839280418931937393919794466465912156772976491305969883099019890926956500692499054853158674932270302990674564691689554886504232861027117616703707189361370282519,411),
      (174,585082987472771663243909419379351175295126022348593370219927907458105560015164120099278316799554146425068963566522872147658491081073719492696714495704535152711684422525389195116519132401339296572157993280070,414),
      (175,36625431397081759523381719112567954241835329846169929734920560805825450260364399652115599603375312412607327124249461208562988987977644716727951242926934334983919133720871763709528517502349253051401426299425894,417),
      (176,471637893157688107173945545527013608300998065227481921389574735800668080739056079379444661272305135630918105445863873731658173869152480894882098025669891663541880232267060264359995881704557034433278145209874428,420),
      (177,16193277686685059878753126427267795081334521382840684419927792805451649557695039629492886236169801410121933890951850057571043297082841289676199444470264587276231987827658411220667763522075207507345966023754233404,423),
      (178,561193747492079799478138826516466519272858315375783280251548819314114110674285875352662631675347598318742054476212570243347862647763118551020163519891720709936977219235990801561408942955870189898458119906450240189,426),
      (179,33439835858482968072507177976539131006801353152941895559944109132330841645783565324996775136382892195021098087179851501754072095791226452403321779294761589265345406752914562144487195764099944173795904064833757451864,429),
      (180,479941350815163076253600050657241404020521119342012658901675183319377408838856469550836479473476217037600889704312578294362014615938490848213408400322373271384986672245457564481250862993037884394032934244380407441983,432)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit181 (n : ℕ) (hl : 181 ≤ n) (hu : n < 196) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 181 15 [
      (181,15595587312513402835616045575210192055681220549545321738402007113805973818453689684455358617500919029235769844714906487088778621744824923811976590246198041946708559823512084301053716592272095898955116311552357819179421,435),
      (182,596435631252042338697515114365702405285179602226201496816639621454108622406672931309007507522624609366647708717989129733442302281665305766955608052382683144707956360271658977214737525176978211779884994041931401537743434,438),
      (183,18703865007739363571010177675524952002402867379055147679306047859958312285103316272213753432842985664689974438907757540099403800183054426197016242707891913284128668208035922588685337791328716306270643150508907148230935085,441),
      (184,608508205550471279150808010183442005034780556015422084921271624685360757293382199212202276016779119767790082325044182290571535319805361734690353504439389279185663541659363875121914977956455208498192394423547657893875541819,444),
      (185,16379323437929373659341697045748868482025832208821318236631664182041552542768155860108949982345072114726725094555350497507422736382744259849448973822489567044443970515006199327343950849231698807956499483348813728055424436465,447),
      (186,536676833012532992440600064655971654236683509563784611595668253013211901489957419006333455875101956480266046810776651344509899975806246594390883482860895763838758934392224634091145992902540298850962913772204596540711906075383,450),
      (187,33798831847302389107820114187299059903905425415428266103436413219616091653676655826628998908922871048545897268114194226932433742723022271312564041046672058956506294193284901203465070034784208125591001149783035424291198019055065,453),
      (188,470344061578566783357005862607689767674868464436555843366424514304208323903612327567977924985122892321781204907203920621633416761110333026734698461641501518903079004424476613628560066624684343155232619650848895706280141592935057,456),
      (189,25264643718492776784589355601116777503384658205623063363394800753462446307678400007095167337913277511980476265875418283499796585973000250021997764621561364330876843487977718312186522390266358722111214655370471205865424420862054714,459),
      (190,961697580862935426333927144123689393901790559272788955854838773144155504844255371397569440735529647059575856193766552086736078557368050345734205968521070147096155724879692751573455793309799388593619512690213066904700091597691641128,462),
      (191,20549508564005702742854094213909644201935989282561059484519268926607809103322580235644893689218417883576319519296957803057960926244461968978438479588536664913058089469806469754489107120947909099391870083705072033490091889944129166196,465),
      (192,471489374602570360643634899708410104483353859777784571062415207109088101450237644736064263587625247777495415272633020236876522718156007473774773425521411500753327333561810069741750836960493958896451144199015372303655342815639929437724,468),
      (193,16795901947388856222616260313311295782043580177944399206125139525347922209314155886983164311703301993971823014062483596233713235811380765707307242021224225699419128861463957682019738549652935552885051810831962801180505370739157014969643,471),
      (194,796460057650239119950918059176996442383530077925361177497249288952956795293514576486108323704394811816768819977660243183348909561118306681327647548699190387395178102480921565596300489380620688100559546937476023959216420498893192923760688,474),
      (195,40338844336226550643468377343942091150333098119180526121437002449872001855724744368556520930957081762110200276221931659944369758484770442815291315205014666209653832520700830502388703221288523927016653128980215357866264801695897432470985918,477)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit196 (n : ℕ) (hl : 196 ≤ n) (hu : n < 211) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 196 15 [
      (196,1167149704118011149440522673337464711189433264804721515964503819667802253433905101581344545611395873603555865850440679013229838690931367377513570394988265412360981950260878742217009936788125816654610126200238571990258788709389145649952552982,480),
      (197,33094142225228301318484617422206077575820452561014025740772399861751878866404165225553499740056112564757967425182210092196849079681832871303681073826596834070158293609330249660492641854168324290588565666549219359796826421745336294856556207919,483),
      (198,905992773837828925475206317048306190777363789542678748802630110991252103900724249762372092386960481010201686494072207792612731806854312015116373022641220453143299055948683337070686244596254163963512349951637553199652709557969305073626678817054,486),
      (199,20598139285436008114378719068556345485272463346660535859997047688614174046467734058597994018718762517042026667626726953919434861216054432951112110878493395802637312062524303502489791507100370446349892114723741186881830719640844598106495767194930,489),
      (200,1332376945095577049791839969801983674198686717742524054569430857200569074023147162353043677813156684157127452539602383316929398763222008626350258220888333369931022852549336014120571656840056578439060207643312680330490647917848299588030213518994705,492),
      (201,42687495058181104623246944884643868165073022215654332386905137100122590602467262685788979204362291380872190020013022484567240732333976967514539504613788510357142248199861105843425910444116782892050612976915251692922429811470281354599464903223703838,495),
      (202,471408870495915429068708669919407221568937476307549902716575020734754984278414448609913350767829275932563309120640727482240071125789255478082838871714271619364560923617162258033235460277801628016537231389631634932834998243387721721250571607992883476,498),
      (203,25192504326136284980832913681965518213120732739611336598075104579232547771809017417620648480683845115136609664014950670734698447070837540499466384394897301625048850264350762913061659611434935357460645468953688679168018198777366690065124190049414464200,501),
      (204,648524188620856548443613955550325643344476523826860092147304307839991821211860107892285202769692796303138948496020696070191865872505004783573195590014319877949432595499080943734533889135952167645482933302227166257444633175107498085486085771090699168709,504),
      (205,31499668288769047420574616249104415864890354455343042831836601125769945205728418338313292779865491111388818002533978108811773899263512926695706635805051344118391150390056587043229283242424334139593985069557798968801248996189715741626975195919469533541085,507),
      (206,551002379603863636740955108694380127817452286927368420254169545884894632152507596047802950828663110623340077940085407868472747726354938506317526954886596018178209053607008450357019476747129916353789728569757130130045332159696644432062755937984867313184194,510),
      (207,14907462185839138969210072425629619382012937731849279378570079019552944768837238809181861966936778170714587010374649143033533654625951808064078590978179772869801583953674478591128567760268535486404786211229184542595692715892688291234171271775197684025214346,513),
      (208,476776919976441704677815601764595453856036668789600003177818285631897837666976464374206987083944136755915094517221170187963499252179334779051318983252673115095763263239335671118698265131642405594856284384906573960818330225780992903651307398515518155582360047,516),
      (209,41016759101897588347408634977769390960560729841215951609805900999502012998816460542447441905448771995983816802669342193953887763559505379318773342002078146310919680942845005086257464157051762640247182498589273055694693502798444666119991559258972360695070281845,519),
      (210,601354675788277068273262767893810803309506429916763881020598445389257350862865211712565909445596728150024178869931136752155254461339994253356782728110709473379841844305229701345976100186331322417504883596357434162900795525461715258695240504151163718710753988660,522)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit211 (n : ℕ) (hl : 211 ≤ n) (hu : n < 226) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 211 15 [
      (211,17404661240698951438478382333309903183109584869647506088225759387568336654619252654388027489853690278725176197218877067309310562929289351518719399486348207973917756751764988342276621585257475557597038258692042628717596420199727841204453869172543266579278735663930,525),
      (212,1167134149685561325399241614795343201116060471666608408795278514562090157760655879093882541274813188911889434314708416277115656306648724805941196860993564443180626673108168500442002510957352342024548832650375111294504055462777313571008842700709815586938840434176706,528),
      (213,20682945235731740997047798919561286527676955198261518030905416260574351468853377148760894488245696720326998086471874647891329969099447698882508603306410068960876807343797759772800764017251330463754205043628995360216706701481859738941594807564835319985170206503107570,531),
      (214,531246143045086325662373518138322654762637909016782838341243471280662962826890647394820682089983997265776188827080095198613636379907620434007185544053071075540034266230750440288223148750158720541539576206476694262495239311319085484320075193172926038606734451924264324,534),
      (215,15340415323002249879594808722437396621975512089566836794828731679845793729159580603091568457884917555843267919343325673203830706056971403249951824440854070885880624029863953722960791465845096049300381598754420101721722671813950199761438404635148593944767193003106819329,537),
      (216,618306025384050611972240909205099099641107742679466880868007056429662479522967288953511729978133757918212010279706577027945132772156661444971743606819909956094695677891325474198266842218506707087733099247704322537155218644737807535456739919500795318097426730762752938947,540),
      (217,43248631458618694229786327400694782296212712901134505876428627920944496859882095503095808082749970463533755718995470481401736100970916079532274275894316228295979506495250939572918617911089882278453419785678012728727818755229361236731351315627191233011912972067519464614348,543),
      (218,567832918228807191264212591377106338201848387459527852185525775532558255180915898472303206535901306711461533179044615106342510397049661278743522776508670859111408285546218684224244069181721681010999091903844827173433028194983290999792744916926452074384670550206168271411052,546),
      (219,34392216322341401035603864007835720503096817610249195850510479890269857216528647578031592113669568016051205847821420122609933013601931798020890899199495676612656695377824000802670349628353861833201151426611297126604382371597493537396020659858123900159990363637750305959799676,549),
      (220,1351459294117444893693168496042406566648317025452166334658982735883071345936156922237359444767561935056688706524734623603257133555538421439726811330523407383277143683241275170673219340477231899908042436360389962823992828782904929877529527248798067090713700350945014111140195892,552),
      (221,15586604064465820755006998277736843156048235951545676592434095330604412266850020191178609856083310937644216265087597312468188077783151244781601281993945681419821750303383020660707212761725652088355150581065023976451682377568922973518447431820638891140894200566984028763107099265,555),
      (222,1104797457736770963041423374825544114408047618224000793628708374156959058575965795516724771302535784230969189459700789629906681662020268028119071569550526742231262761368429025600071954911299785890681568241340790504650241940771404755502777474043859792546444760527121664135921663711,558),
      (223,16799509594696815324183588529167971040521756354732334549779605002953721954098653916407925382845718614027639753012410000682673502092175783452016433638882870624932680844587502239357079007153512445735275834204763914616354781170939320647601637020362393276552597757466691325634516070794,561),
      (224,486025149792212524581503908204576371105533304159453727289200512870193382553204658976219812484874594173296799170218773354502778377812204809536038987768144090040195571649013822460844048141116506606009768016713698047151593617377847755639269209607924346141089668486612583108325654966163,564),
      (225,15584037462811254941514336833358505764087245395980671139743532531677872831555675966575376300196742864378801361987445215297310865895158154453116167920664580207364762510968859143328019117677791256267657401743168611020193603055835967367412331125058693824791986891692578784064337339895393,567)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit226 (n : ℕ) (hl : 226 ≤ n) (hu : n < 241) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 226 15 [
      (226,472633497988016336537234517099921485016982931986684432239018331713738286671236202231916590385841651787570886951018281254322736728066142450970327647302612562026448437909216653690155712448877644696118914127181456138646499608480950492757377351751420356375045130750591233936236893562164649,570),
      (227,18499414807567358356325960909076657426705059072056164926412734539262130318266691224094587188394208098339878591934195485313247503026143242010935909477162654086486488067331045321714515396484444761449152873670130318024388093577617284733743263065377078169171079097549707874137541313790291699,573),
      (228,583288815593462483329142129318428256401138623194427901153260782942580157859704078364163661107728266997142351913394312146577947034034464412900820850996573903932020554388003231532158447057354750109601761327604301288372054217500452578545425949983350234718985644046235413955074002924609960195,576),
      (229,20070940148493701843851032163563211110760000012106725530954918718835854202937786630084259738858527202007628879579364738351460690931463716412634383340577675837245410775359061761081961818863312407728887920490151258190339960734193282222184641307553741690777146766578946446020093630898372985708,579),
      (230,690088561129817992161830311163770194762594539678801666452555791904475838980779120266775837110395634477833621354008438574181757444609468110997948766555204978146497858058735940096853246313817716722650383506752640788146351590751423981492623018094849297498663013769811756755387226481231625332022,582),
      (231,15440150329658334588971109051958585477903436639685829752752329127769416530588330838750329485240188179233797521101927447305223858472293603700059132668668182182511410772610111521882037487081716362104179603490174999235647360151959326215150752700180845648998076049936576315081015816367146377691558,585),
      (232,711817564273486145778379321017786413678607623978534485781914140171171497492605295435643831398500310895289243171237798732960111677676827224998273287679172562101888225600121520227653762881739978183372710765476486950192952866357396929785281979616311834241983005222743469321052497359552855869630103,588),
      (233,20813967506322004255227997896588142310072499850721106059647131596696895337988579301155942513482877336976712701171002131907440695535083538946035574235791589166526292475733139572920128071373159188134559652847773722193570523037105619921986350207212617606542603288513614892737284862521301093617049915,591),
      (234,850177945164212350514018877648633805616290583229416085462858275284828528247377331269123452763722961547496726076931387007025112012415262112416309289090304960239238509912392642525215647060286613011796553132454913098244617422141263642687653737033425909682623287211155127573056199868308301807883521717,594),
      (235,15107575008525833048372508994312633004750079951732659869903550739941764637930584633568086621462764483710497588731256658258391892387440250904406520272917796161443001614892379456935690675415978901028554414996626681424265512468091219174394626984403853441250417879304305346984129948700179682645420888171,597),
      (236,471406521191894654445646363732957747873278757972772524957004139436852812877024942385021478514617356756912501664634737179041994625283194466721139922920426658095483897119135931600473541827235848648771215537535314896105512324491038321309019811147019629757589875474290599365317606464350684445815048642438,600),
      (237,19645408934996864820000106004741427143748869859758165384839225015957960688373717358486411822631668396581752347666754321807334878245912175045881929691919378741576195760100201387277301315963806997935111142448287732830258418319918578176844877410854552808518731824682550336532159899616482693522760883829907,603),
      (238,473768154510455090613480346682219137626204489349752031684304750973735489837536819882014486429527304881958511752720113469792921926242397558035729514065852890197227129012985517600120180700440485679196962339199901859284414371220159717118374403644528192143241454069967299645003704610406661699796266519685753,606),
      (239,17435096859503409034291870204648800303822893848970957725752143510627323982044791591767007108584798029618129099049669551983672619180846550987406694584501909260971662784010719511323678672876937394298236672457561586151168267878480284380045789401548215028406086863562251817026718601470648807634306329603381515,609),
      (240,476825358413818574094224674245266265549780943733666169763622097955900330941764405659928754146502488669117299025835617935287047547923858846913627179773242336611181736992279231324478203568472921529532320986856907953580251163467257161815671996497793913791215511020297996072620920165323566819851511179480679023,612)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit241 (n : ℕ) (hl : 241 ≤ n) (hu : n < 256) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 241 15 [
      (241,14907180921471322380006281854278148499812321507367689392171337149394214624639731364001072851586558311352372074871488879087197138507351845200921276825203274827121307561322825545375412478370026239842178209252824065840012471863653972102779093036832514878625519947803031874836932494095579042046572378917231897267,615),
      (242,494241643759224694757979435468852425277553299557689920510697192383378184011310325226565691859302094224754509107740182225989502686177069286389372798898830598123404983543688501532365093266804641982062843596826576676540690764252848948861986849142176757468296031373246578673919107692906591393066774568246867451696,618),
      (243,20650942608564488343715404586272196318482007070996455430943767784422700857436828272692161862614624916900266194515333927967262450315517329034159562327574031293930552805996191665013814885139680789021361551137628702436231604718709237342554534584511763836824912801134527993694360251178137715532605682037296221514228,621),
      (244,757377344685515545441478563148634124987803454898008758713419877762356826922836868552490583502521514913549837335872078650567969006687459045915681611812239866731039755018072834799551004052953804915334757188154464298029781743808685049543230361693060930728390026206467933344098976163889933706481808421204314204642817,624),
      (245,20548674527674106946860254346720604626387790881993980027049916199718260423810720891438905345661207387690477574076824927061891084245571892382805090411511532083625232071122187320139009385467676825050243731214803062137899569831813968879095360463850209811009848659564297410412082679763674393908389166347426688932415964,627),
      (246,1258660669967844129912866202713858961812388815462657716626862603703599987753800644233155305553590329549791918466455076376027237031883109524788035948641349113505559492691503101984957902321533462900730112677607909238817755914968048792296304940916484685515111759649270287093876717346246731211816937134887118535876448388,630),
      (247,15089142543704139926360314965722566718736751156224373087279279404740765833252232606191754841713885600054381049910411103279630264979473190453128099194857461506524480135984652170255817545710929131719121053943435035813524824409026419122641960160114287976939023386183385783833849489564064540532641540121190005813807324789,633),
      (248,652584269072449648044713556497330732793474288627734985469135544651837417428881357319639759053225139019847409470142814596655865461939567433499497800188138144622075938658308424875961242017360337522162692994378264997174963507802732259129763020039757953655134285858239606209470169177472029410175610830318049000918257361728,636),
      (249,20555347779686633710562478822293912224852112746003418437415499971434716639197899945951737581261539140687608793613068998249370157967598674184332061582970972242499844911010780555858710381761870015340946495432246452741536462775995287564558425344626901949735439019351690838432682768024766319227225287760803891821899766289690,639),
      (250,574930658812871316634054020862844396891422488782384700620452773183234362279287360533804259863350105295217876461961376795923494104070096265783493736030434549700264722582700679539969884464356403424622207677233506162791485085764393805673353260233750092414710838262046039488087587720343809805386020136493905532257349091269517,642),
      (251,21029135602844885747855695875058555003940548345048905139557132003766285893801365692459825818413210450769290783188972405998548515413866140681395802454783985040202837094671968009255689266293548149917347060167895696524656366274344646708770662595870489599689419876313720705084337991792080273700320059156324972569540776396905294,645),
      (252,471427869439491917090152149315178748359838420790778866245793738038149923008508471068396908189738619187696762716622322779584638825027862374139236578423669343861784332166895722655263487669145564910689692355326542199042046435080040187642822268090609231753206213563997493805086835737163568692960074840569746317382484429798712644,648),
      (253,16259233150090394808854707037673469342579957470791445786646907632857465056410433412246371193697307325265449248884882113799415130588400491267891954026379384979204663156927826379336163238295492543128028052224393743521939771006156356937703452004809680891098247396104445869745712823358197304597179884180794790763107447114506109789,651),
      (254,1198520107566922396113808660119126808471995799290565186343093039060110134551373491590267875731315370648193206532816302054079036415064514228824850480833329017650263900031693768802473069560781644488287093605017523655411333356240021551682301218142881178076555626066105078685491065349988106283721408038604785887732893287918928412039,654),
      (255,14907844319197937801666678544135848091791155694525842259390870616132318572800199585444738077956564335278920707979462197157195283342242137806919712145507914673915964368378867466804401023146658708213540811737817572226936494349249919453692517527159261373345829053007828933732872681051881216516919971846683780802542156300802637304578,657)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit256 (n : ℕ) (hl : 256 ≤ n) (hu : n < 271) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 256 15 [
      (256,583303319229763874609010708702208732429241255295703349043816891744352722710756258719437877675200535317351128181776193792668268200884368015055325804846756105695303972053152754747065333087877755953584076925903593575345364483041001058667437106521517508087213797294519803315713506948023477424928450563603252000793500201316974878934139,660),
      (257,22235657225365351184713969271039897076637155520507892954181806073964930902017015871552198500211428593304198735887239225579079762141270208117927196181032632321726218779065450754491234533730778635268210130666365618728604284411205620690394462488451874414890178390093715983244299390903488763645181826837876031567921044964900302075261878,663),
      (258,471404522912373237047581736754680144615503930351584213716362929390084520953189000306968925718451455306436628807050239339094378031776159509940440556390201344562938543355433875999419934176587438095451711376551026358971047695462583545863354747513910611576780963382016486955519457110540159000513214600079081744671603714092567553758375445,666),
      (259,21114555221037601209095386457056291152561788557162991995573304131886358581838207291818407765089957888791655175213628541748176650258462517026959369779591530364650665035142228941293354715559643204752541253849542516044011313852688097721139675390532184537289787125089381762043447708190993380911872856504541551188047744765997250863266806306,669),
      (260,1087318919790719205266154017738328440932807108638349114073467709268848726442876577695932804700291295074487312062383111098275214421696546497481607425853117961326156852107420141411559738984311577746406457506187685460653026327630249808100825810265919827158992219591039300303477932586788159105363507092083039560401852054336766722653127053897,672),
      (261,25730185509249917271231128409549650496044279528622366231183508409673420751807522461126049505430779865200898976470226280809911939556127250382162200071741341001966416293816421403238066124720359744839451006410545544466522621620380536852088557638000672039477953967130590005532027758722009850768237195854641144453155173740046826767075637627638,675),
      (262,1199467560055561578597564412382354924405179518980616673889649768331535026031415489626142031543366557953661173882083419185897678490116884719843860254883936098264817690566790786370164600680760748908486903650609769545764231970446049701764555278111843935577267040056531073073343312668783490839062828419297296112365037031887657365700069396767172,678),
      (263,14939405818921817561921815225019507626576149607673915680896288620541155760893081206404712060560098306866948394056467374992772875661600856563362823602292221011434433103889618985651192490504914785508290190991449489364598821292408365188098366689925049975660893078673325191739742929152382105786079414995378929612548034526419026505989624112479121,681),
      (264,1012109343027019109944998409514777254088762730926145416767803669923574649632693307076131193046876465100101020125777462127224615786661310144316217796349429236484431562563685422501880400220360411926623389070246050055097104668535765589551982042442316661481709602053769379947751631386844508495242773361868133581818054308608728137601437701940915097,684),
      (265,35415028601490256346437083527705125515758049311045062025687011772439754757609083311316443522675295218903267495768068609137486612963851326671006036276857622213069849012171797926088030429692959064956162839247968338452502092713688604437246906251173770880074194272734955020264588555304038869595559423383820451685898894177972839036780270136312136847,687),
      (266,649955729588028406236731254123042138878696433363096882980024924549751852803017650464445881116443127317769948280474312335284579632817370692185106643736212290254733333038430790685770757686201063021323126629071167992522934116342675614635805578793197008043748943993094935229296765370170827824803331926226092115832389177920484587180877348476218703243,690),
      (267,16470040838616196406911252441684319170793329246472612528045453930672856389718071671134514340715939145594543334217916393297284302829379160801731274929431813336017027385765942679511274958674426168802189810493017818792323151673420179369484847914487567508665632073554081227372449076328111945917449865474644534913941447628333857190625697486635288678158,693),
      (268,492386255316135347046985158667064207913866405151066248974945700719362577208558788985805535246951140074811783128238487070602888429885913479736693122919173819974993697026998585649856277197193353973729899897766604951777379437649254492414699090112025987085229127837267655265005232864817258476131693826366931307495697179383020641844701719017190603688754,696),
      (269,14913176188272045060600146648962345471212531886170862527206732806527671872561497945927978882799778458472991921298782761736555304973774397495189322877644770801471577875605175348189461097364976073807832505740848489127341808227805090890329067397992788700029846537377506188735171223013413344554121148017934506990959040510620766085265933556985842480898588,699),
      (270,471640526579746433927219715628820108110620875523089348338633036650725153411032366756014256534159430001736612489109382190741595703383923447140573310076941997758172601266120683257072690864153306085317046963385128245498932803384810884845679215609548305499659054097785033322804202600487377552700983942357050330433808034291524180280932571224792301278604082,702)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit271 (n : ℕ) (hl : 271 ≤ n) (hu : n < 286) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 271 15 [
      (271,23501893656704394010401654851283246262673617525901263290392690686693440541004676650376598349281775538665479440961910184155774982613072481533964427428432152987907175444401823570627036611926914810907359593503862239914099195443124588604572616140377068511806172450136715339069867823219545230952036409961531534934033643733414439936541236460860811001028778926,705),
      (272,1106084412814150564902004380815825004455122058545926824763038012502818190946184229957700543022658597974122891951417521999586390058482981758691478846150306466606652689351989785223335286652050242979495237881193889288017908156411766774490529418442427196151845402455555190222562208276914488869160331118189111366377680623234748454362443475479918409674706280044,708),
      (273,25002054400041038288405654866928038571857169054667528836480833505791210736148173876227301094131234691320402188914009774173610264784368714891022794240092867933879094835813021277673347208270491467349465642216832715166188326551422538931677670601918301801904755383970662292084430410600210586727510275714745979973044676013834954615594416298544157750231851826579,711),
      (274,502359955054386120109102439076487621071933021128107647010623177803927137832607473875290572164830629873101690688233425801078342669926402542445931842416731903601382054493310241113288262926837300041280774269215434123583467337721993222340649244969620592097237926441474369703951576069708414778800571068598051159496363969001318919731351195197435304785553486329511,714),
      (275,29739839310955248610334874610613652900831906530572379674004596552344834496571276083579164381319218516623034008434962115096185125662056098138163955556554790010356080540001220300141781956760887078092084505239012507112726769308623898547889842647752351383286829187587588681007651052016998337922671296049170509728292185156598580404094084874588107896838603243720339,717),
      (276,649632391606537907735858257087627213694584107582539131780628616110409855828818543308926682342907191856669940034646270144940542057736523070938099352857672434989929386653475606359301334907637147410810086282711898571534857466682118677121940407872328588126290715807436874718482049868155375227767746145693004702420319841204671447202317206580824414179302054612258382,720),
      (277,25538681301786966832138111449470191041872625708627243738475404424747075256880727383334528786804634159770506151134521745700783878186588580606556710456615542135547768834048059552399285443072234411113767677359296049677808790597303436655433933466620103495155358912912104270797571829957608562086778188615952658205897949254499598975888951214560907127953801916535831783,723),
      (278,747152223199200836737641273850126738418208054734427157835783141544267963123500063410983961715522599874570678119832858997259264218411580849581953086475763698496410448164403875400238250834534936812500596639454702977362417717473342258331359735077032318139409235415048599391263343609942689276388275100732573022207112514506745886750382878123835649194691461261282473792,726),
      (279,41739975829237794639420988919565709270032130674448620157207966378906254576636758227382276675523229376583893125775573657448760797754858287053970410185339031033054321186484265177114846012164344059809520879993080242369956344866875281145274927156228595299161892453297479916039455424731296784723332384033438295266050948874831966675117646023555386858834396418452120822369,729),
      (280,1231471600610549298847635624695271515920131351808496035742981105698544157945568469339104492785689990171148905920820331477068687840297963670390312425184063478502471203653497052633224611268318038328107467065904624312713949965030578414216131182389999515684453688420323018220345322355008705081591896546259430710456979247977152733383075858037817965259433653476144624976867,732),
      (281,20065515304727181718575101873509614044051245677616810715246601947688493054476460801817058288267449343079108171628779904644364827495405963463103326384609197947076994772812052329021257773914020386893012510797328931135659142433723095527895054125822168376795295348457797645210850538982186911310727031713130590545728640520836458348306323640049684619718328424883264326991518,735),
      (282,917726674699087748175244386635246879064223217162176587772151188174340341385249888363869850813152993452221443030196363982542627404581482598976181676697398023203973732151873253800820167353124298857108523048000452110110036565794230379502316307721561391521683022885483810016104195595302876375828084894394984265627968507330408799619854182329866047296090748802221786448711431,738),
      (283,23286116641149774252855044223289973456806729743875856589273578895316025117219229642134852555131871715758920641151561485555431518518623007032674661523559188332956899493540240350657160954331762322729354547971169407404803457450263356358126362699718378101173118528513331245744186868841560799902257416145611755261414365208711990209459464437684239289595117211506601990077307795,741),
      (284,520060019886781762604655015534008487120277653522385221656496275172840529689759408176934960269204180992980200418988247846027704558634355303845377682962547793890204970936846948957022766934612063654311146946834391284414505106653682301964476939053444979470154947408425521214189060689235795970350196775236238803670527013697646914879297564773409763181266253227336666844824405133,744),
      (285,22927326628728222186570407985972341998533222857360521353114249973193509052876104406353016860229557294616130017434143698617130261987794761490004599575614999075978351892262131610276102976977804133360778413001399665497830354621490549018886050674335607412290849119106749547209128501933491651673732009213672498240100802482048953340685263251909868544611983667222614847968997957265,747)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 35000 in
lemma bit286 (n : ℕ) (hl : 286 ≤ n) (hu : n < 301) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact certify 286 15 [
      (286,482039879827700938533008239504829992303576381843688088941299136099522047064187240216480187303693170618034349481517806224995114776281842131976589274427662928154748607834628525008761130519598838361399487090440006016823414057362635468749289112870051453192144541559766270613486720394624762108362081969477681555113532214401428497101672659508156935861789752624978741440933210011833,750),
      (287,16859846513098611908194970530551278030730310607781681484326139445451467478576936250809811750866351188508168552529889726664664104708877996252103594458309912029848856971564132440931027468787057967941646592605664100350047701609385761386744467854369215942672665955629472457784559457787507907748621712064264414587394811002441207207376559357690160476957503273314882596566557597855394,753),
      (288,813894602648433978692253094768392997633046702626320307212245192981373507775439425188245366708852234451873025343494723672750532525177326348862815473134666292807964302686040305337971073067216829445461586281358762095632654818422109383771711985785206034284721991557390449010438549265702677163118398466395045915589579809048769816110101883040385214305649913756792419727165537613391684,756),
      (289,21029651091360037978702739863674280060398457164757606814190876974636274223256177194757012242582137076601258846969572220966395577811444910005351832552480672639439257732193156408034896493139191129682572780019769847439886612354418074261992392901897250585746389742957053081486747558538186358582249463708751979926440210634288622634809247514151171588867157634428084032743677145215851671,759),
      (290,471407002774933885947245708044668920530912808654368919513679797947293132018323448199055425038701179107424912460200820205748857856158853536610729199185443403924794694340170445237437364583401957155534046477929403850282903030584287559579931522638511660727636416101583197509590551089140724564453121852401364203885988111388142392229583674935338586996704051299024008391332192696850731297,762),
      (291,29025065411000476552162944539810537011062404408812630374775967430250634527818654242770246806524052366698679240831687808942951128910501566364788414987927044364781266759060732695037941080662347613595263120470251666346881710968258865113276270736970580820538336323147485983497133250039520322267633910703844812038563632897665211724486882823175372346511195171351809108537111757992055211213,765),
      (292,604860516552241343886341508648772771237051265311619866004171241992232821991880418676595856748539313701453771358172929154923008954573806638388530991197440083630594853961334445700538821667519875787714732337250538194494679471821810813566922919147724008392525558444326721362672600295549663296291095447539660134197483350782076511467296062935760906042869679194746406309291670819762622266121,768),
      (293,18587690826142241465045457891081342757929185569843701132589190222526621692154367769448279393972776209371598274970780988008787345289500274545187161284529656523850976709668582938756247649642994377794722790319928423567572051351661993153486169601266527131479676131738602638394454628767014286768691319069708435678374862329813906954755922618027952402127083036122427355727233832166310413554223,771),
      (294,493514178562749121822140001834875826428535274473712312477468462945227527170318078253313580027225254314013474535919397266234350864384686623662397110556906763139818437215765667480481497631745444753472325281498639408728012938083460645918002851988603634483691798271207335168977168609737354796071000321059297597331269254952383747897548839400853616127369292676321524171570573820395092599506311,774),
      (295,20553477672707016189754638339283015896992344991983075425835933659350161044811022002147145654731978403637066853939295280307347568668049091060656702775604994916622957297187664966055222084315403089932182231195403267980894549669556951548936848050765813228680426786733786617402300568653410226278461363334326970164476687029232039025222526174667246444082059130652600372230601600244179592439363458,777),
      (296,711339795332242876798472177435959899102899113556459673916949469641622102168618418764232788764346472754908747183455762699551587712296118562170207380408791195744761586992901936949912295520388861246452644881490505966948242682675426188978835116121800977162924536191354632445781847771439803454619334013742099519732121642982243756521889608929123323192668702437559824663596364195722991122956036415,780),
      (297,19088274997583878685125098052351237931108230019917890564318977657679705866115217013868766901135397670130121076284610046170612763597803383090301364177137987876632753663018918619884783074225119813491082662688943795338858757179269860832610886375325423686499647490362610711003176508497265371808220157265741310777232401583007693454040044404298683237947815827852370312792227587294497769866859149737,783),
      (298,1060402963238043415947037934868673561186914239280390091664244805005450695784379932044768362629838335972372118925916681961974410256389855658131277952327804525259261896455595209422860011205323406191772854593899470506095075222958561364600937982304655136006974402641220354749901850518939248568041369411837365987746832667366428164994078839441237977546392477149971729102391059904696548374730027350200,786),
      (299,28697463874454687499367173112245933743463212065169718596096635648561990900266465077211247677526757285061944057718801178482690092057680700039019809617381150918907236820790338461255329824684486233795032528102254424199123126006132924299989581801625451030096566571773128956970635781972416221679887638987200169561479307391526716425856779628886388847217626194805827604149470464341295688678480199236075,789),
      (300,492730005626227633575987721095120574964335275641338238872357236002644389541711746807335378279794193600885864420374079125052232344983508691414720596341285892756187552561584559549938710078977352507940308798176803916907947889567166072118581681333740021750092582060928834649149559340161338323365809205530625172944308260249321961238559183528456056123496480072503875017242129733462518718001855199554730,792)
    ]
    (by decide +kernel) (by decide +kernel) n hl hu

lemma first (n : ℕ) (hn : 1 ≤ n) (hne : n ≠ 4) (ha : n ≤ 300) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  by_cases h4 : n < 4
  · exact bit1 n (by omega) h4
  by_cases h25 : n < 25
  · exact bit5 n (by omega) h25
  by_cases h45 : n < 45
  · exact bit25 n (by omega) h45
  by_cases h65 : n < 65
  · exact bit45 n (by omega) h65
  by_cases h85 : n < 85
  · exact bit65 n (by omega) h85
  by_cases h105 : n < 105
  · exact bit85 n (by omega) h105
  by_cases h125 : n < 125
  · exact bit105 n (by omega) h125
  by_cases h151 : n < 151
  · exact bit125 n (by omega) h151
  by_cases h166 : n < 166
  · exact bit151 n (by omega) h166
  by_cases h181 : n < 181
  · exact bit166 n (by omega) h181
  by_cases h196 : n < 196
  · exact bit181 n (by omega) h196
  by_cases h211 : n < 211
  · exact bit196 n (by omega) h211
  by_cases h226 : n < 226
  · exact bit211 n (by omega) h226
  by_cases h241 : n < 241
  · exact bit226 n (by omega) h241
  by_cases h256 : n < 256
  · exact bit241 n (by omega) h256
  by_cases h271 : n < 271
  · exact bit256 n (by omega) h271
  by_cases h286 : n < 286
  · exact bit271 n (by omega) h286
  exact bit286 n (by omega) (by omega)

/- Sparse triangular witnesses, n = 301 through 2500.
   Vary coefficients by multiples of nine while keeping the order of
   exponent pair sums fixed. Then each gap's repeated digit is fixed
   and its terminal word depends on only the two incident choices.
   Search these choices against a table of legal exponent shifts.
   The kernel check uses just the resulting triangular indices. -/

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit301 (n : ℕ) (hl : 301 ≤ n) (hu : n < 313) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 301 12 [
    (301,112053485465131039454176470474823837814517551668065385602895216640,795),
    (302,375334609309541805601129759311967455688508418627367874389135220736,798),
    (303,79144584613172602629544781987104280419437375094184893488303120384,801),
    (304,319388632887220843430488627579277820149796748205413836221665427456,804),
    (305,161421219336140210922385645541070064703885552604912345982641602560,807),
    (306,273315864274529046844164911870166850112090053032337249866071900160,810),
    (307,82438041799838076007761024544908092168135941651230075363101827072,813),
    (308,73794901690105637248082345823824107276150856581461916393472,816),
    (309,18085755488359912428817764489480957599562609275490173018112,819),
    (310,230534988279861791464640225312519930556342157764880733138292449280,822),
    (311,177879641205381595250364937702256747876973715254234032577322409984,825),
    (312,342430726218101667686364451539962310702030425397058879862522183680,828)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit313 (n : ℕ) (hl : 313 ≤ n) (hu : n < 325) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 313 12 [
    (313,125224905366911003262513003284694431226218740300107311075044564992,831),
    (314,355595782704901524370330467140956553426453753493489602660984414208,834),
    (315,115353049487283702652137387645940393403803666350486036944027402240,837),
    (316,243702819247245180612050860740670461730251503124874338135471022080,840),
    (317,200920562288353852624781148383529013254546106186843832136103903232,843),
    (318,227248980445512039106475753176575053758510664316925847309600440320,846),
    (319,154847406850824241111149887372031828112244947053880859790019764224,849),
    (320,227250270390384096819753191653643388951394755847503434484120051712,852),
    (321,168012881548888366856619637807065639467708479728975599812108853248,855),
    (322,299653617269951257358833020956335903047652364225448427944588066816,858),
    (323,168014030258794969275144668879888810884168078712020713061061107712,861),
    (324,227252603118792047564715829429156189665110939748443040411802525696,864)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit325 (n : ℕ) (hl : 325 ≤ n) (hu : n < 337) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 325 12 [
    (325,112067970665802955812948599200377180972412618599034748832092086272,867),
    (326,227253843630649481414063173677507173484633120072498930629474992128,870),
    (327,85741040955710451029985716303718156088893920205341808089738199040,873),
    (328,230545842175880195834952755954287268507529899710834757091128123392,876),
    (329,197636812642898248229211293807676097206621338892521046535919771648,879),
    (330,418134734823774413152035553019705121378539399793478356954954276864,882),
    (331,82452497183892690046112663686684807685413053233722285304351965184,885),
    (332,227257423933941188076132866325941075239558976355281038753425121280,888),
    (333,79162845490432846243114834182551515967199528767610097480516263936,891),
    (334,391808942066295257761502894190552724961147254845275704440123490304,894),
    (335,121947173893727453245938640184996907572107385184075723273476882432,897),
    (336,276625046385765434313883279149394337594402568372065057310308376576,900)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit337 (n : ℕ) (hl : 337 ≤ n) (hu : n < 349) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 337 12 [
    (337,115366196879980230386406462720351031904671561114058091299586310144,903),
    (338,276626159786878994139707102419651229034826349086510214780445032448,906),
    (339,181187525525229201067201748416413347159505259917593220349307052032,909),
    (340,247008341021386401956643773526553392659878106085818511879999422464,912),
    (341,89040512398954255986370584009574113422794860950102731541736833024,915),
    (342,237136466311845525038660089400415726224094842876879868947794681856,918),
    (343,105496942857844250628677168531090115598947073378506214359285088256,921),
    (344,237137522434641460479210823988904305222875262856657187041165762560,924),
    (345,89042901621375289878322355181059768846227091719227872291777953792,927),
    (346,342451213112266439620512287563886208609043880658946122095788949504,930),
    (347,89044064454760796871207184927970575513128773761111241006340440064,933),
    (348,237139925780447301651757394138136272420277584932896485392589398016,936)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit349 (n : ℕ) (hl : 349 ≤ n) (hu : n < 361) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 349 12 [
    (349,98918491590935503780721900970992255269645701712894082172381495296,939),
    (350,237141095675563842724450305387970234822227666084035160658649276416,942),
    (351,89046488985974873262107816476520517713928701819567583295084904448,945),
    (352,342454842847090971105934019867976735752326314080941203867841282048,948),
    (353,89047708313180217739775193636240308915598777593561275450182877184,951),
    (354,266762658732391250840822711295697372331137576195706739138629083136,954),
    (355,105504216451094937643092736365042168798170301688356611930372546560,957),
    (356,266763835689159881505271104702780930460510804843545451142436413440,960),
    (357,79177258503812416513609034573577635409179971193821422246735306752,963),
    (358,352331437153275119529756718264665314853984579575356463783449927680,966),
    (359,79178555510334880139497173647122276704954111645513214467303202816,969),
    (360,464226987563638671005688158159039772932244625169789221066573357056,972)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit361 (n : ℕ) (hl : 361 ≤ n) (hu : n < 373) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 361 12 [
    (361,181201038558663502986239786685135253010292787749858884091814027264,975),
    (362,414862826150827724477269647606924113918261596109965537287761887232,978),
    (363,141710113989841242878767271830807752854817836715675322523091918848,981),
    (364,352335130443679144649466284328250896883541336611673639119734915072,984),
    (365,141711255638021862163931541921501070791210849654271612858403119104,987),
    (366,240441958273298145372122372696906707151957773235888597576460656640,990),
    (367,82474159467289496399937779639990342913927842914849025730280521728,993),
    (368,230570151042079369661196603076687763086377361474749435244486246400,996),
    (369,181205859376775305091710806555656624492709513095297497717316861952,999),
    (370,230571169502875868927749007912668891425290307689614645787179458560,1002),
    (371,141714892434589213231488630018405579202619188389350682185876062208,1005),
    (372,273355697983660268386050422683449539637815807075246839834664771584,1008)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit373 (n : ℕ) (hl : 373 ≤ n) (hu : n < 385) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 373 12 [
    (373,82477810387441634955338030837986243049634876495666884698880491520,1011),
    (374,260192827500333309547836053487295916647426573272356513327866437632,1014),
    (375,82479145840707134583970119168640073732038406502790526239508930560,1017),
    (376,437908295781156054705490023355151463921094731264943562710376505344,1020),
    (377,82480351044126027779547849030058584644032528533458254798011449344,1023),
    (378,230575929115793336065551941505727429118105518806453919602845040640,1026),
    (379,82481383628469900004296610232453093758329970826288456335641059328,1029),
    (380,349053689207089163834539622431761691625962780472343234419882188800,1032),
    (381,82482747328694892592991899592126106712759289214444518402048483328,1035),
    (382,421456879158120521958059120256451194228129095582700287153408606208,1038),
    (383,82483980779324890794380952555992969387954955709982552980921909248,1041),
    (384,273362964515190023289285862981155986232947327799231326886468116480,1044)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit385 (n : ℕ) (hl : 385 ≤ n) (hu : n < 397) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 385 12 [
    (385,125268095760392936894291350832466636404242218615982656966770884608,1047),
    (386,230581033185291294303186509352087516205190379476676067236811751424,1050),
    (387,125269555967285545607259414744230674765518487248646062130917695488,1053),
    (388,273365296462944521842216858880105006239065321506661188676434591744,1056),
    (389,125270495181275098542234063552549582555260286865075576369333551104,1059),
    (390,467536057476670380469586948492737638363215761967994824253409329152,1062),
    (391,95652622278220770078781027271437864189621814079340030347747139584,1065),
    (392,302986853238586781611587717938024787142890418882163430302928740352,1068),
    (393,214130424736135915308247436495983290227797380404361898732932210688,1071),
    (394,421464110380946280619523797641022181379251465463968871501881671680,1074),
    (395,141729134395467688361463498696140220572666916084812763334388948992,1077),
    (396,1519291011032005057172584804729640299204848788535897234380116452843397120,1080)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit397 (n : ℕ) (hl : 397 ≤ n) (hu : n < 409) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 397 12 [
    (397,95656202580993538453513494550462141747366237299290412554918518784,1083),
    (398,273371386818073438913651428359739297608906611456978779918664318976,1086),
    (399,141731643667456044184663165613859623479244235881736896774433947648,1089),
    (400,441213783811490662732435322283063402597895112296887388001960280064,1092),
    (401,141732827686068326353815288872438435756070538227089675098187186176,1095),
    (402,230590461392532975524061569569242309905485201694065826107630985216,1098),
    (403,187808336255417305535799810053414341710389034340146958464128548864,1101),
    (404,368814036074934174040069552581144176794494930929764232335603916800,1104),
    (405,72624019226350981756662058594911607658150922109048255373098860544,1107),
    (406,388561462301483264921591809967417659891087616230464405424901857280,1110),
    (407,131863360246768708963800037434443289093580846818313522185179783168,1113),
    (408,368816404112140218274494639938635474270486776229812020070358614016,1116)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit409 (n : ℕ) (hl : 409 ≤ n) (hu : n < 421) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 409 12 [
    (409,82499414604259513384134661351001717410043126698204480889773015040,1119),
    (410,477420995610699075334349875060207730067178920128029770897085456384,1122),
    (411,181230985823638518624384991531426578353386876544465567399905886208,1125),
    (412,230596474072233817892208911926262690550249925470370937963295907840,1128),
    (413,181232085101269806577280872903471991902061168672686143745915535360,1131),
    (414,329327960550821707184081993170897566699490121835101744887775846400,1134),
    (415,82503051401026844729856485408080522993409760474102042008553742336,1137),
    (416,329329190081198845641775894778670330981605454954373927430877642752,1140),
    (417,121996327525421793104478050166201529845550210210823826602727792640,1143),
    (418,441224909983702422430952540527639965480318619927970918182587031552,1146),
    (419,181236000447316537832977140317733456838447471984222092279872774144,1149),
    (420,329331543994907465085387865943050526965657932272283734384914423808,1152)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit421 (n : ℕ) (hl : 421 ≤ n) (hu : n < 433) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 421 12 [
    (421,85797891904914381205448446413625735550541786192207697942210912256,1155),
    (422,329332713890222302725478277665563121993418779454470531163689271296,1158),
    (423,92380875228390722301101443406207019271738813321586037097688522752,1161),
    (424,233894909002330936040479419525729823129281231106226694955899346944,1164),
    (425,566924053017812478157286998862167491832311879311928223389199384851808256,1167),
    (426,411610374136512130494304311514104726238617751092916272953930588160,1170),
    (427,85801486331056803962515223276247881186484965375183586850080079872,1173),
    (428,1022446278976523204994276008447316885817887999946377408495202893230809088,1176),
    (429,115421548368154585991461196959915290136588047328245646678242181120,1179),
    (430,263517641954184155278414180424476786651536376230368144793096740864,1182),
    (431,181242972735753538250616101365837210215730349333517666156278177792,1185),
    (432,411614046241801997894978321416987179794577061639899104274886729728,1188)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit433 (n : ℕ) (hl : 433 ≤ n) (hu : n < 445) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 433 12 [
    (433,145043336623580555403445141317398147142700431556759757153345159168,1191),
    (434,411615216136926957208806373372067952815721194169169212669903847424,1194),
    (435,181245404328231529280203167006719477738838582597672608515008331776,1197),
    (436,263521229318585442051137270589568107451451289356509835548275531776,1200),
    (437,181246616594188112003395129514655373023446505893676523046633979904,1203),
    (438,329342435548997160685910828274870903974083276658221212042120093696,1206),
    (439,635977734030308173502525133468845292388884262128979521306417582835982336,1209),
    (440,329343626629543824455539862069007190840689402330243461087100248064,1212),
    (441,181248963445835889044496207972705153902310393021192668470097764352,1215),
    (442,230614594499677778059870596468967980184101933769365290024610889728,1218),
    (443,359917048916956364674028628955047690227343856671794302283577696388046848,1221),
    (444,395166235037876914071519358204960456799930489253275472779060559872,1224)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit445 (n : ℕ) (hl : 445 ≤ n) (hu : n < 457) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 445 12 [
    (445,181251592781823816806346597717192143462446714615351367972057382912,1227),
    (446,395167419056558038881501392465604253130929422164870655324390350848,1230),
    (447,98977416331354602879344017843096858668543808997027997406482014208,1233),
    (448,388586773942723161014996442508514735282189932628359596969080594432,1236),
    (449,98978586226666073196424632162198490872711964229478154303089590272,1239),
    (450,1974942603273936706587881746563077177088627008787020741481310764808159232,1242),
    (451,181255013018473710702139117856409546817622551589351908255719292928,1245),
    (452,454409339181657136417918737887935527253531659089730820712358944768,1248),
    (453,145055160329566975019583631695671540068427232981630240888132222976,1251),
    (454,240494993518850914511003166731109170503601733668998188150328418304,1254),
    (455,98982405843833252995131497655342152940379454535023689636245692416,1257),
    (456,1974958034819368555373103991010585334169038725926145436131499369946177536,1260)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit457 (n : ℕ) (hl : 457 ≤ n) (hu : n < 469) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 457 12 [
    (457,151639805528506101020328554031891957215477515408727659043033776128,1263),
    (458,263534437127817286732963603189056915167030548824545673248657719296,1266),
    (459,72656540111017822367134704052579036981240272152510351916099477504,1269),
    (460,388593998103814518365388497811728348222222325709058116525513826304,1272),
    (461,145059938774506507311300484064556094551850695332581825647999754240,1275),
    (462,1974973022078492248362511112178684676443738951670383995180501243261870080,1278),
    (463,92405172335352774603452957365906294731988354609237527169185030144,1281),
    (464,352395357680440833767300569114571651498307508642705701774211170304,1284),
    (465,85824227488782735180073093973103756058487002308382310853249163264,1287),
    (466,240502231803310242610658096549301502190643267693050603071353192448,1290),
    (467,98989470723668616383266600962661586880760598673302060080898097152,1293),
    (468,247085240246540577151056667195390435600943505721973767212943015936,1296)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit469 (n : ℕ) (hl : 469 ≤ n) (hu : n < 481) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 469 12 [
    (469,92408823255615847114543312247962965360647876247263511174504382464,1299),
    (470,247086509005930506140011355796993356566677441943783724497964474368,1302),
    (471,98991845822323402626693054370481291082001436378034447472134938624,1305),
    (472,477458482483726539285156721757964640610136508365967056753190453248,1308),
    (473,217469379153260673014109205100686094231883299474561770563998130176,1311),
    (474,247088820549306610928652788423575497717536364043395732408288329728,1314),
    (475,122031520898753284632821627840669165895515433685676258253301186560,1317),
    (476,444550810376140213371448123433422756525009442068301141467699699712,1320),
    (477,89122446643438297976353669468253459106226745193752548256741212160,1323),
    (478,418223810837948626704508116752008600697097545074548143616590241792,1326),
    (479,89123623600396806960775595716607937647440155450292276650518241280,1329),
    (480,474172070562940775013917592918375980650432011802233431770148634624,1332)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit481 (n : ℕ) (hl : 481 ≤ n) (hu : n < 493) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 481 12 [
    (481,92416047416552308537184505391722131404186825070222250221016875008,1335),
    (482,474173325198848432037396220686609303361760507383909882412717686784,1338),
    (483,207602348011447855905458280042630316065619998953268342194153512960,1341),
    (484,240513121007941913003065298850543270034326163393650115558851452928,1344),
    (485,207603574400752205591722461658308618014338752410612605849325666304,1347),
    (486,237223100537290130996745893394988349999074682108946319400726151168,1350),
    (487,108874778434506401729479948198332409008295860882505000010257809408,1353),
    (488,266843359526127813329079128157295609474781276063905617269719220224,1356),
    (489,207606027178754416684532692034440626877355017858610047807437004800,1359),
    (490,418231180154317601633894731338556481089815050567528024036775870464,1362),
    (491,207607246506038705704354256612557990622617161145968433705406267392,1365),
    (492,474179407711622046102086729371755072591413081790676640957608148992,1368)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit493 (n : ℕ) (hl : 493 ≤ n) (hu : n < 505) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 493 12 [
    (493,181280567882000452964704031000795605085356749160562090886487007232,1371),
    (494,237227949599973076161577791321427394924822029022949539618577047552,1374),
    (495,148371499911477741886826026347407336071025221004985960067519586304,1377),
    (496,418234838136219294448314144818374570212305631993851076428168126464,1380),
    (497,148372613312981160222254189309031624104154136314343827573827919872,1383),
    (498,444563920105876877246958887656919773473880693726515267863442784256,1386),
    (499,122045969997614914410656987442262757587114537659279165191543996416,1389),
    (500,444565111186514271063477882749758232512314622163632730373148311552,1392),
    (501,884597145990951356554997436155562334226222583799338932074795057287348224,1395),
    (502,418238425500427335671806228759235899237229773805436610367537512448,1398),
    (503,204323381504406088581147860139395834036978245846309045379354673152,1401),
    (504,1008835675650467859078891848534735731553878357633214568091679102256275456,1404)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit505 (n : ℕ) (hl : 505 ≤ n) (hu : n < 517) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 505 12 [
    (505,3189245376757354195741218991767864180353385212532803570734010545100198106071040,1407),
    (506,362293475394092269635967421834068797873579671293576972985116123136,1410),
    (507,387686899804400287448365333886672927554622973683798633256071986024611840,1413),
    (508,1146880627017273767316617351904979517885645218131693640281905356817424384,1416),
    (509,636154941756795740091828725583499481635590796257831466626740964400480256,1419),
    (510,1008850811003803568988171498840416290040470072408917144190186237385949184,1422),
    (511,511927279031416261796298634038055011769453895758443706929713072530718720,1425),
    (512,1754244471448340320440661466860187620951224081662806978682320107755094016,1428),
    (513,788002283315639879618146259316493445501949479654813513105547382114385920,1431),
    (514,7184166346826483977382191627718227123072347093383136636211706050426244643864576,1434),
    (515,95727382577853399881453684622248707548693027303263272468664958976,1437),
    (516,273442304750099889188564881849860488232703155762998326221523755008,1440)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit517 (n : ℕ) (hl : 517 ≤ n) (hu : n < 529) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 517 12 [
    (517,92437533150730165655893463837113833732327563453471785750626689024,1443),
    (518,1947508237932263238912207832838320010437146273309746952502929355640160256,1446),
    (519,304895167820253620961912895340174807521438214843317078057110728735948800,1449),
    (520,1229731228570965290054930454372890696958862130553513791371752322881863680,1452),
    (521,429132677269095271808716284336446494088651462114136645781724798082236416,1455),
    (522,1050291385382806618862208197281661761249502499062111818137654625013440512,1458),
    (523,622386718833805759655276816679375921181305259775807552827201239101382656,1461),
    (524,1050296499611555328461257104889972185538534054178294001815384759330799616,1464),
    (525,304911412247700275969012385956449175212863708530557019454283323217526784,1467),
    (526,1864707475434062759703904122712703555291177586688756484128478217669582848,1470),
    (527,304916615334752772732009371948545329846194133478294091276052074666049536,1473),
    (528,1050306550356224773761626013478785267113559062646756230969483872333611008,1476)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit529 (n : ℕ) (hl : 529 ≤ n) (hu : n < 541) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 529 12 [
    (529,622401676474206784960897142102675973377713080933025771568363783900872704,1479),
    (530,1050311664585128841435380109067794429065791209588195142172099664540745728,1482),
    (531,304925731432001943598989386939417697147575769130848234819175621345968128,1485),
    (532,1215957901292727860186638408481704644579315957852779844902497809326268416,1488),
    (533,304930697566355815706959043254933884846181854980291017609605669282373632,1491),
    (534,1298783738024549694260421431273685844758943116660762220473852203713044480,1494),
    (535,622416722971889214389533376249763017982716152500095454216672408595496960,1497),
    (536,1298788941111524511791978314984636737772994328430186403198845001172836352,1500),
    (537,304940837167411393213042379176495937611178955726939267870956207253471232,1503),
    (538,1160759895217196642713255100865559744935908863965645970566198438549209088,1506),
    (539,677640254123837621573039394837542285105518187289679206197328828502401024,1509),
    (540,1050336004894573817557294099416734715528858094725238344629407431948640256,1512)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit541 (n : ℕ) (hl : 541 ≤ n) (hu : n < 553) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 541 12 [
    (541,415379892463311922824698014789982726998103341868784594008994250677452800,1515),
    (542,1050341326457475027622309500107753593801070762267757117276480480613720064,1518),
    (543,304955942902475602204710695578555231104846040712080246850676530321653760,1521),
    (544,1160773987321876461383228501000567574712571143712375550475092184747606016,1524),
    (545,304960820179555131892076435663587372416967226186676761247984814806753280,1527),
    (546,1298814943379775974977107805412868641206617735212446876781750180622802944,1530),
    (547,429198257230662422324958527732385996802026497355203665568223174722797568,1533),
    (548,1050357426077270673619203432342159180190095862910794942299484051083272192,1536),
    (549,304971894427227515011083079274458019536835831108595008674281942269173760,1539),
    (550,1160789478105387633036533312402522289717391586401633705978719617841053696,1542),
    (551,304976890180670480433498969146330973730966814436952628271988305092255744,1545),
    (552,1050367506441036273975154578054255226415813411177938034281495601452253184,1548)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit553 (n : ℕ) (hl : 553 ≤ n) (hu : n < 565) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 553 12 [
    (553,415410074315464648240860784597805107023179025164586236355565411299966976,1551),
    (554,1050371567547481884594454947416991082121956804741264646667605066857390080,1554),
    (555,304987266734495300121953992285717635841285150707805260659763765448048640,1557),
    (556,5853004236364399437798793776674057746468781522306696144302261830025124172898304,1560),
    (557,677686683690963899024547772515816865858966003023502865741255087850840064,1563),
    (558,1892395699392659199270463083341476855828181008078777207588622473676390400,1566),
    (559,3247716571623268608231715272939528301732567924053360819900911640343671074193408,1569),
    (560,224103840224062837103891434812572098657956422476786826767168249856,1572),
    (561,732909750805039738743921384371389750737730284032514410650853275075551232,1575),
    (562,4289873023158083031221636392806661763291664035014881433447886932216285316030464,1578),
    (563,456845991879187982890763429398217992940630544538991259581153476627619840,1581),
    (564,1892410834747178927612248465729596719009604471937794457080650670785019904,1584)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit565 (n : ℕ) (hl : 565 ≤ n) (hu : n < 577) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 565 12 [
    (565,2726716770412768951882587751440990625210979639468942199205055044511438749114368,1587),
    (566,1271258629669952077350226757364295187943496258144042899181854714782965760,1590),
    (567,99049681478097295328975796862263689029610458083963533978501423104,1593),
    (568,1685368567491129179418394775882601752915737643579345991578755587385843712,1596),
    (569,705323788383237930898245412209137961290148282553409174995324286343831552,1599),
    (570,1947639934279509541600660129754189681663700574330495781085552734181818368,1602),
    (571,318831245430620004186141435465140151817926199029997504262346710173532160,1605),
    (572,953793426476501641795074277878321300529814230703160683499384429888405504,1608),
    (573,898582713816802362370114604946652553893860148754913210895729029235990528,1611),
    (574,939994830820085627638288146731632607167643590384249130051817932446752768,1614),
    (575,898587857664055610377747413283063296260757249878337742510617510807838720,1617),
    (576,953803329124492169091047962292929895767299587470670870753973624155889664,1620)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit577 (n : ℕ) (hl : 577 ≤ n) (hu : n < 589) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 577 12 [
    (577,318846203071415702444834268582570939774840891336576550420312563629719552,1623),
    (578,953808621068396088155368631221372737772117038791150964425149669100224512,1626),
    (579,732955383949047780987117766053987827206865574347344314289696479989981184,1629),
    (580,940010203126951678530488192961157614973653078771341757809411629578141696,1632),
    (581,214243473794595533189722282663165774593530666582548228592968368128,1635),
    (582,981424933183948856770193619648018219592401175690500437679443724445483008,1638),
    (583,484502421413194215273700505317558106640318857812912770135226455564107776,1641),
    (584,1547374090343097527792761113790569065644974305188786711309465976337301504,1644),
    (585,677757065212589540081496591149646213825702905433824517698622057989644288,1647),
    (586,1229898596192612260867596997368630174640535994816541112803192409105940480,1650),
    (587,760583481181389826808849913034321750827235989588887211015824712085184512,1653),
    (588,953832839632387372132196571580018237012745970212401655008773245629751296,1656)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit589 (n : ℕ) (hl : 589 ≤ n) (hu : n < 601) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 589 12 [
    (589,484517467910164978009111660794482828691178724850019808863889795165044736,1659),
    (590,1381746217491356773918638310200249193438470144258960887002532312590721024,1662),
    (591,760593472687881085159310267010265678606132548677171968399871088903979008,1665),
    (592,1851070221515605402864061657911901356249388596854004412979358066622636032,1668),
    (593,760598379583676220920464376529802884061621472547411117811157307985969152,1671),
    (594,1009062844207958853453240583211707450698339619144579803256792371746783232,1674),
    (595,360301198641092484757705817017926691100634786908526091526563790701797376,1677),
    (596,1505993112897557833421391993535362442523560731996960010477140139586347008,1680),
    (597,802018243616739270325928689509732970659765270758714031472274059192573952,1683),
    (598,981465978668149605965042344823875819627163337606619325022333958884179968,1686),
    (599,760613633415320484054886024265868327782244735819190312308281652810342400,1689),
    (600,1464592780985740444059998479498440694715885925208867173344091530865344512,1692)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit601 (n : ℕ) (hl : 601 ≤ n) (hu : n < 613) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 601 12 [
    (601,608779409814520818161030924013225886863955814245494880478755905291665408,1695),
    (602,1506008100156667402768954511595038819304079719241239179174044484118831104,1698),
    (603,387929648004593665733183649626339739426606013571603175713173580808413184,1701),
    (604,981480422911551666688018138485061630043005821490728364176279380197163008,1704),
    (605,884860291868505924772601247256586177911290689939150370798133580327657472,1707),
    (606,234004579402230034572524125030612311927044542077888700312921677824,1710),
    (607,608794693265190618775051597316485395644268795242691037519043358886666240,1713),
    (608,1989145729899517379534040813465887207776788271146919454861702340502683648,1716),
    (609,470764689672888404533184039227569760207350503352406236923007472573087744,1719),
    (610,981495410169463094048593114990746931413531610858885877336712198367469568,1722),
    (611,85912347811502004999078395409446843612078331060997397713305264128,1725),
    (612,411722666019386531944812759406547559007241677682547668767894265856,1728)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit613 (n : ℕ) (hl : 613 ≤ n) (hu : n < 625) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 613 12 [
    (613,733041322098927602087133137526958357171216605962589176419281719066992640,1731),
    (614,411723885346405365448753751731917106655212135110536277237264760832,1734),
    (615,429370123634393102734109341223166099370012889992463165855709798246981632,1737),
    (616,981511019428935966710750351286468041204658997398892069933298506292559872,1740),
    (617,305143714765477297295847708259047305286430976677847989206900274743017472,1743),
    (618,1050534331023489177686733353939756318590141384394607034341647820845105152,1746),
    (619,360361947392872731467891931987307669505880262071216932383029116655435776,1749),
    (620,1050539208302936744027344706781285705496431862882278399767644396262891520,1752),
    (621,429385466323727565764842671294354962366835436184746702494799537566867456,1755),
    (622,1229989892094702806303154287659148523602980053843000239777279029048803328,1758),
    (623,305159205546669864490593178084765265221545613553983614831284693640863744,1761),
    (624,1050549199807482885371669336989356400978857188379903770485468478959067136,1764)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit625 (n : ℕ) (hl : 625 ≤ n) (hu : n < 637) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 625 12 [
    (625,733071385474851064382148360772746706187824914914776636768671397686706176,1767),
    (626,1050554195560502931064663543223548658181098773564790681621632594695536640,1770),
    (627,305169315531032632083203074160293081158568632602655346334853242450452480,1773),
    (628,1285217839781355420147161129899162450208282719621869802900250293464719360,1776),
    (629,429405597431330895545423169069979028418252164881067031398785028822319104,1779),
    (630,1906380398387901426532051071852921638814410537922869706366648269938941952,1782),
    (631,664069419365808550476349412673378755318337076035584508796154067001425920,1785),
    (632,1050569419773043976903258270672725259033276103220462078950407941242183680,1788),
    (633,553646098405666433035869759351312761033026656914380202045190339396665344,1791),
    (634,1285233004754562507016770660014524313885541534074691587670714426239320064,1794),
    (635,553651479206774077300996775026152676948331471326056994607466692047831040,1797),
    (636,1050578753076958269644730169741467477427416202933147607731764152382939136,1800)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit637 (n : ℕ) (hl : 637 ≤ n) (hu : n < 649) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 637 12 [
    (637,415621390043955448563263879198481921107838853679857888266214934558654464,1803),
    (638,1050584495889103833169932367823494364078544506335648710357521178695008256,1806),
    (639,802124516912217822407068837584535747650920185242783243666934566981025792,1809),
    (640,1036785567814229991471350464457992733052946486851850648326332800580009984,1812),
    (641,802129275713385082940732412454573469054168114441823751224688575897174016,1815),
    (642,1671750941165941247452793864863607018451898849586136979229936701952720896,1818),
    (643,912562440080295145525269722204551621862216656563704773063800252256780288,1821),
    (644,1050599061898630870276891352618873802419132731719672882543374490690871296,1824),
    (645,802139326455651182719235860804645970468007750615056444765677855537889280,1827),
    (646,1036800495835020923811772697890388611317620729813357619843732842843078656,1830),
    (647,802145306221637018912093761018270030173571625676499449765097023071805440,1833),
    (648,1671766224616286993066114486444076326411452645446082039122718719010742272,1836)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit649 (n : ℕ) (hl : 649 ≤ n) (hu : n < 661) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 649 12 [
    (649,788346289286902668903183424518270361371093588927331285221701065197625344,1839),
    (650,1423308618455703880110954966753767057013406810637618715799385072882221056,1842),
    (651,305228872936244619289344220351446253619397445268358993706248064650215424,1845),
    (652,1409510141249269411179642613322720899818775663494184118222418951293378560,1848),
    (653,305234046404560324867762387718281871782733381448527010307996511678267392,1851),
    (654,1050624425712319296336964977170982103475259259109777000116391167520071680,1854),
    (655,788361543118575178625759496400574335993198507475357376309221230042169344,1857),
    (656,1050629243751629435249362095237224799805985313434810051731477214079442944,1860),
    (657,553707143347766399125335631188898371858931415938857158049590456174886912,1863),
    (658,1906450776618770595220313571213127808742369648374820545769434409708036096,1866),
    (659,553712198338534650590074556003122865806216664053889225764554832968859648,1869),
    (660,1796028225757587570096541716673465992028493456587184708006923429531869184,1872)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit661 (n : ℕ) (hl : 661 ≤ n) (hu : n < 673) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 661 12 [
    (661,76069474091228839962209214874046131876864558918384827311292399616,1875),
    (662,1547570293787567397908701610914365433361208570722844779810919878262366208,1878),
    (663,85943767851042300478674125772839179166006963677128182822185771008,1881),
    (664,1658003086287724456035732589336299183229326836431014042044438950139322368,1884),
    (665,636549030305090785646046930259071035945392591741552805846143604313571328,1887),
    (666,1188690202569503003053802374923478637240339460060959514584924000822337536,1890),
    (667,415697228090063781719663580159218024783051974264524709672273039250145280,1893),
    (668,352518254723401705907817272070940256189494718292548056908667502592,1896),
    (669,85947383462324135726842139549042683699098550965220668702154719232,1899),
    (670,1036861376239741157197845758468497236271923922499977495716576474384130048,1902),
    (671,802205284875409148155471493742471087423426342170013565682229046225354752,1905),
    (672,1326739758054107299094019889501543988069252282908806021504805170397790208,1908)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit673 (n : ℕ) (hl : 673 ≤ n) (hu : n < 685) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 673 12 [
    (673,912638070793675095851695157640838110021975088100676176487275717100224512,1911),
    (674,1326744546473165511165224288540812143087887472803999500703423351968980992,1914),
    (675,705591130303083459808822588370293192029016554342056617630975740206669824,1917),
    (676,1036876511593284011195570399659706434600735351291578539938239455198298112,1920),
    (677,332901764091573053644255151446703568366189225351872012017256117484486656,1923),
    (678,1823680482281742788240869369912638905120157079646944975272194168438521856,1926),
    (679,912653295005483289684610510085254189172148423159844916571654906994057216,1929),
    (680,1823685537272962206013082604528167404094841018246459748553474548946919424,1932),
    (681,457143278696349474691446271394447339928417309339693706533929126742835200,1935),
    (682,1036891380377672391952931023403964409254488754348104178325190954273800192,1938),
    (683,705611231791583572772481067248748414371606174206285649964937851540176896,1941),
    (684,954075903749750359850128700090903736896506201827720512867194249706717184,1944)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit685 (n : ℕ) (hl : 685 ≤ n) (hu : n < 697) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 685 12 [
    (685,415742723009511638644939579502194602101565168273561147765155158397517824,1947),
    (686,954080632930722187693554807603923845309986298774037210289964650372513792,1950),
    (687,332926713236936077813682704124647026043204708319104583043570197441085440,1953),
    (688,940282142528548760789425052922116133006253572344813436074558153871532032,1956),
    (689,332931886704427128765123167966305191283224172700577330556121923277791232,1959),
    (690,954090772531784827043289660450037750919372811108229290049595182863294464,1962),
    (691,319133603635997406264637561954836233265295265760754502186196488237678592,1965),
    (692,954095827523137633306324381350027561300565474125573571723826551694811136,1968),
    (693,457173401311014494526685995358732593866162841513126730086244639050203136,1971),
    (694,940297633312045808763845010193843490779468054796178484555557138770092032,1974),
    (695,457178456302410455867518685281566270835476974845787654313811900863954944,1977),
    (696,954105789410998026379163267540043367718837236749181155071220067154460672,1980)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit697 (n : ℕ) (hl : 697 ≤ n) (hu : n < 709) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 697 12 [
    (697,319148502038607855630621988544372314976849149970194021204320266928668672,1983),
    (698,954111081355247186136394867160031990826220692360111106418258211662209024,1986),
    (699,581420326336339955888309346902966923435667568473515179773920255096692736,1989),
    (700,1685701137165767974624934389788952089790758981640889191397112328294604800,1992),
    (701,581424966660840910366934035462923892067881010869149921641183158041149440,1995),
    (702,1699509944883227885306923875711007136225859098565376939696866407276699648,1998),
    (703,319163667010616800995516215064081663768777631433538931222217136821641216,2001),
    (704,1699514970256577536835530410907679446995428735547409528401765843665100800,2004),
    (705,332972267395305958318403924663727306630555019241914377006035060936278016,2007),
    (706,940327696685164191471723052173991243675607488275170289735716938180796416,2010),
    (707,457208963961181037098624515112106141663689096010329906124912195822452736,2013),
    (708,1078367583217878541472051213847983202695996362482124581347326330466197504,2016)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit709 (n : ℕ) (hl : 709 ≤ n) (hu : n < 721) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 709 12 [
    (709,567641818943442416891854125197237240298950832508023688171974837773893632,2019),
    (710,1078372815923590150129446241975193189605259593245818132450924231674445824,2022),
    (711,332987758177689605093585093889027604366768414475081364948374020619673600,2025),
    (712,940342980135692757279860983837377636837053682413552726899125750548127744,2028),
    (713,332992516978617551350505569652890792502614333579311554277745467158839296,2031),
    (714,1823771501739115578188331174198096430007133287133303311727938782089216000,2034),
    (715,319194352386804702623009606103857162951532913549893969608799851012775936,2037),
    (716,1326850730904422530817639814611033454035653130508545611355115060030734336,2040),
    (717,333002715817484890175837858732887940173785657073080204011359048106491904,2043),
    (718,313056344499895622087756174351649246888962895284372757075358072832,2046),
    (719,333007800428618055897893277853901722472104095297027854937465076830208000,2049),
    (720,1823786933284935038200642698022397042479202236449587056000169720624021504,2052)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit721 (n : ℕ) (hl : 721 ≤ n) (hu : n < 733) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 721 12 [
    (721,319209369262628267030192560055821759514150363664748607122762893777158144,2055),
    (722,1823791810562994580389711108939892109817578054757374913159052157743120384,2058),
    (723,333017851172899890053484541863207376815262822054205647152766267027357696,2061),
    (724,411790033462457981017342866349123203195268003010571684894169014272,2064),
    (725,333022787686508298315668657309266591326748608618339817734257353945595904,2067),
    (726,1575338992821639161355127027171340631101172880553928048440950816046891008,2070),
    (727,319224445379399790282485554578576682020571391916612068093547755690065920,2073),
    (728,954187083933999178434342162339154822349811860774273326303676399413182464,2076),
    (729,333033105002450739379397986670115038549886544516174122304659776699039744,2079),
    (730,1685777228605599802808209254645174086692456810994608702559344616463122432,2082),
    (731,333037982281813565784187852227360227452530406362673322098991759576121344,2085),
    (732,954197223538705676006885057184432833690309861422584092447941797607636992,2088)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit733 (n : ℕ) (hl : 733 ≤ n) (hu : n < 745) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 733 12 [
    (733,319239817686963384076408333550115396900133294165434591572628673852989440,2091),
    (734,954202100815221051071583656140034360436981886677685478727845721441968128,2094),
    (735,333048062645607412901335256399256178816657472338772569703640974658322432,2097),
    (736,1934255301603753402223885004987945217542263814640226939446152967376887808,2100),
    (737,333053206493030142785277517006535171078493571051835195657520050485616640,2103),
    (738,954212121939575014386583215851344180345361782173473584400609230851481600,2106),
    (739,319254864184730554213848759871878076005027148542823747692450570956087296,2109),
    (740,954217413885487606197789678208064156754672776749206227465270741139300352,2112),
    (741,333063523809430812754594958236662815635789909697174027251391529660735488,2115),
    (742,1133667465789165184568606817642763304370731485768839345510121475855687680,2118),
    (743,333068519563451271630763789427244775173420763894605944905119230056415232,2121),
    (744,954227316531490645780407181423017772209432202745527220682224838512787456,2124)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit745 (n : ℕ) (hl : 745 ≤ n) (hu : n < 757) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 745 12 [
    (745,691964141053432717530738820241253784555468102409912964088694437631295488,2127),
    (746,954232489999369308246279998004156252870544109131152057338948645871034368,2130),
    (747,333078807259741249104386405270834467065797930484296677780650723730497536,2133),
    (748,940433808763725847466267359803351612433160815789514267782892951123025920,2136),
    (749,333083447581965184632738278637256782922115551724480831912102519942512640,2139),
    (750,954242599982216940399092682973660294097817974623124619255380974554898432,2142),
    (751,816210799507915165063311604811718525636878070013307982771353835078279168,2145),
    (752,954247506877025786536604984827324197046937713129094550757334083414056960,2148),
    (753,333093912993579069354605399352629367880766242369378677548419768702787584,2151),
    (754,940449299548300203515029926981689212056928845073980001313506153508134912,2154),
    (755,333098967985813024261068157965147093481550926143405740730839964410281984,2157),
    (756,954257794575690078131496191584888726298622532946201882488318930631319552,2160)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit757 (n : ℕ) (hl : 757 ≤ n) (hu : n < 769) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 757 12 [
    (757,319300553322238966905166126914176406828691538338850983787614857718800384,2163),
    (758,954262731090017999159895203467723741292156297401333650387619170931204096,2166),
    (759,333109137204801923734671512685286113253377809489400239196476023174422528,2169),
    (760,940464434902630834259450500808381033455751991388640636644169167162441728,2172),
    (761,705808406065359764867008048039796775280124542677117846960484881306771456,2175),
    (762,1699661298429553478971510091470723064814990393242007602007325966267670528,2178),
    (763,319315303629108140373835591541387639041241084022950562553308517471977472,2181),
    (764,1699666708850229630207909091313564381640665046495413482986273279312306176,2184),
    (765,333124213321686434351082275127301670134387120517848245272843749096701952,2187),
    (766,940479629497358608190221219732914210366657656956212423493326678831259648,2190),
    (767,333129268312116506746377810531500249004737868916596913954089553217019904,2193),
    (768,954287828330727626697096996189428420570060343847402181601352860367151104,2196)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit769 (n : ℕ) (hl : 769 ≤ n) (hu : n < 781) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 769 12 [
    (769,816256501761323286502934461376808381778714492584026223304986559773794304,2199),
    (770,954293061036869217092188847627993614940159266924799200958794495330525184,2202),
    (771,333139467152146678774073412922587176124950703692017706249998942943191040,2205),
    (772,940494557517458274594467363068685570876605866747601581428414976350691328,2208),
    (773,333144433286169433829293044491198004844340616610238384855461669249048576,2211),
    (774,954303171019300991515436727606135196851241641852978151303774665071255552,2214),
    (775,816271666738138923479510817832050020891161251084056040456617063051403264,2217),
    (776,954308344485551530367558907410575784296504498931565993879353964473483264,2220),
    (777,72848162021093793384903213874141181709519541899500088410746544128,2223),
    (778,940509959442912819667210253390348090067214110468718445413431671620354048,2226),
    (779,2034231293491889044274033166016409112780349161182159056842331103016497990762496,2229),
    (780,4929041033377345788147682767054529681603666690270086872605791161744624133423104,2232)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit781 (n : ℕ) (hl : 781 ≤ n) (hu : n < 793) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 781 12 [
    (781,816286713234186167916180764220813428919747513023701035427856019777634304,2235),
    (782,461190310981235726195811990423895107410622967510307736559499214848,2238),
    (783,333169471289899016289272753430901547007692769787894134549440224375431168,2241),
    (784,2017198219299352571650880426487654852165028077180719789400967327490408448,2244),
    (785,2323771989780319070247480178446924753795683074083085701239633063941182293630976,2247),
    (786,4408037905756178644676053409532029746912912930617823081939384284432831836028928,2250),
    (787,512625229771886030345630294690019748022725656850172659339793280604119040,2253),
    (788,4408057492915680830404698315853841507152881733695235763796081774168689413808128,2256),
    (789,1802753581461043176034557807792636312358539452854221887775061124845995740438528,2259),
    (790,1727339122771497709929467549863947193974276118968154025977993534282022912,2262),
    (791,319386488124819762827468583252529479399050341766868395123707009390854144,2265),
    (792,4408100145721909782396686879513399865131415607872080858383435752081468588376064,2268)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit793 (n : ℕ) (hl : 793 ≤ n) (hu : n < 805) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 793 12 [
    (793,540247126779466433856261248195625389894184231468688865087860082557575168,2271),
    (794,1133798938339813484874752709956453059072044689966293705868432746519715840,2274),
    (795,761108285366780151338219859069249108568995406112891128075105377373429760,2277),
    (796,1037179692593920971578910991036774071036481227434337765005229500455288832,2280),
    (797,1281774982420583186690902512046748236367631343804030604080680328013918471880704,2283),
    (798,1133809877656189846682956393952329742952052534637615572576473644354002944,2286),
    (799,188046792413817998583007209318290481488831639960858373229411852288,2289),
    (800,1133815317696173220730872020381786074803756402939550909152894606021222400,2292),
    (801,774926837712855187424627437496613907599548015042594475448606434399526912,2295),
    (802,1037195775758621611929979840816115028603149362989062362797155951277801472,2298),
    (803,774931744607868039277809738756261110303057795188544263439261668575567872,2301),
    (804,1147627910047281939210367994355351728845938148190613940611435852905291776,2304)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit805 (n : ℕ) (hl : 805 ≤ n) (hu : n < 817) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 805 12 [
    (805,540277693677768702018340331858337234977669937437347799432966168562401280,2307),
    (806,1893021511252851158057107130596526626248515881024373200493991777987108864,2310),
    (807,774941795351712830142763003819265652182235255239130335873319424730619904,2313),
    (808,1037211029589476529223731737328418756326845928312989216268143017609699328,2316),
    (809,774947087295976113556991966989568560270553038096292751024405855207284736,2319),
    (810,2017263085096207501138273798770993323799657202236044426020757566120796160,2322),
    (811,416062312983137588779320739842978140363420886811866642809259955352641536,2325),
    (812,1023416755006423032982462463466085177287754065678261166828209640623554560,2328),
    (813,774957167658437646247600453544465774354377966059291175036561444882399232,2331),
    (814,1037226135324942472645836629285015843679830174098342842888474275168681984,2334),
    (815,774962429984027694127270442186344850649416401864763182356723902022361088,2337),
    (816,1396121914775008948351617336637707250797696498314937683009568404590845952,2340)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit817 (n : ℕ) (hl : 817 ≤ n) (hu : n < 829) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 817 12 [
    (817,788771751063607848167957761773296060228215022915978632885865215308021760,2343),
    (818,1396126851289491443117816887447178509898488118475866311333952991271821312,2346),
    (819,774972332632871122517340642833781727283062903148442776252115204442923008,2349),
    (820,1037241063345916225762496618188857678748292085695405067890167603242582016,2352),
    (821,402283891194196140149007959319037841993127915818900426140329549781557248,2355),
    (822,1396137138985978364788776589673002596758605620773184148320306278420209664,2358),
    (823,913018291042495020122357406471540870948320628762808665060753348858994688,2361),
    (824,1023447920869976981272423690383873841478255522185668995564445011584057344,2364),
    (825,526525257705556952306731350959182488762153714153106835026010486545154048,2367),
    (826,1037256287557703234669448904156697379297405873967980504555615243667079168,2370),
    (827,774993595847969253565376554582064632806126169860757843429237721533685760,2373),
    (828,1023457912376425868888725476026973830006225157094452530428340424543993856,2376)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit829 (n : ℕ) (hl : 829 ≤ n) (hu : n < 841) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 829 12 [
    (829,664570676387838226615143545188412875989534175549224148962544434447212544,2379),
    (830,1023462996987199670924604817706293516378992059350280229217162377810092032,2382),
    (831,402308988437746157133823426078340282461918377238855729873483532016754688,2385),
    (832,1037271719103246502275929891846693374727314510755185032323980570824646656,2388),
    (833,402314280380839545345832361558575411960931023870117404465372885057593344,2391),
    (834,1396167320838955745010009830966182675699224395561314085030038625860100096,2394),
    (835,416122943256517481166021752012981015934513756950120574654928600659607552,2397),
    (836,1768866648938650600667994316955840307704765907769054607288143537563222016,2400),
    (837,132122655593001084479439833401616731191310707381747567487375982592,2403),
    (838,1037286558264514320621765174059939974468220799686991053921554713771573248,2406),
    (839,443739936598476524627566172238467485393164218796233011912786374681600000,2409),
    (840,940667358564380807774660865821048004447676629314000794076923544780644352,2412)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit841 (n : ℕ) (hl : 841 ≤ n) (hu : n < 853) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 841 12 [
    (841,540369631329030545635446577621685149273896810181451225662257053095641088,2415),
    (842,940672176604198607165504384357596868455553925085803571043572157447233536,2418),
    (843,319518405003863415717553911949080797423749598754896472949339311437340672,2421),
    (844,1037301664000360813623920848340504467949980806268030431202903683639263232,2424),
    (845,319523489615764741874662830406161243961282712252024507598168180620992512,2427),
    (846,1189145392022929339342955936556175954718176584112280686176535913561899008,2430),
    (847,2903389772263405935865364491166842970566032465678637045799855571313217806114816,2433),
    (848,1189150476633001675032987269705058665630966081985080162284180304659456000,2436),
    (849,443765359649698165084038091486862660802630171872216581040997354814586880,2439),
    (850,1037316858594299240930937491841819999938977897354152596122369796472553472,2442),
    (851,319538891541772456877933831993884984773769984749771174182637981617414144,2445),
    (852,940696767029490456703338263432669924966003987192800893654006676958306304,2448)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit853 (n : ℕ) (hl : 853 ≤ n) (hu : n < 865) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 853 12 [
    (853,2035017043692142406533924983555667503641958622386637593985172523863888097632256,2451),
    (854,940702506551437436103019735842625415225411772401328318069004032880877568,2454),
    (855,319548734952229769229013542522375780643502648848091942161798118102876160,2457),
    (856,1906952122483204939644556215262599661795096330221377316652629298469994496,2460),
    (857,443785164948167305970446837976342572468404877850683387617266157566681088,2463),
    (858,1561870113554227896349259490148138047560965471619410503387843712822820864,2466),
    (859,1282427597932079202471945038089462549225863518236666052378412004355219869507584,2469),
    (860,1561874990831413351989976422948525783820876486541734150356105217769857024,2472),
    (861,319564077641342179814479664506041817025589384872359563928450519874486272,2475),
    (862,7245752148714661041705882669821316217231692430245432345863335240626426723155968,2478),
    (863,319568954917710042716206679232270713971849674667958969387705473205551104,2481),
    (864,1189190679610921495965700450617261683890528492691425209534460500858019840,2484)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit865 (n : ℕ) (hl : 865 ≤ n) (hu : n < 877) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 865 12 [
    (865,664661547733176733142000971670974107955626609212243105882358572820529152,2487),
    (866,1189194872357393513658021031509415611122062408144359673457302305195589632,2490),
    (867,319579064900085323324668047323862807774064063087443033348402749834280960,2493),
    (868,1285825458932622385108419074968097935845292168225265838107422221633011712,2496),
    (869,319584208749125191384552093084922076620870849490822429329428281031516160,2499),
    (870,1437667939681454000424376711053495560381393932767799932521013758051196928,2502),
    (871,761300253236281557040044943556990377000061663018377400490540112770973696,2505),
    (872,1561904340058066267559782013850014063993565847262832934139656669558824960,2508),
    (873,319594200254798857039049131569946697203446402901887695614986921903292416,2511),
    (874,1009769861708190924952249352274770913313390030459613478104644425829539840,2514),
    (875,692292903061464924190167633786667906723933804568049291381779617790271488,2517),
    (876,4003722479280217921745679446489831929404981729256320948730054335471725119758336,2520)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit877 (n : ℕ) (hl : 877 ≤ n) (hu : n < 889) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 877 12 [
    (877,761315447827746021650857040572095631113013130628893341975446603065819136,2523),
    (878,1189225320782095045051261662293543202859687115302721619449945148281159680,2526),
    (879,319608947270873895819145892418373111971082236115898320370698851804037120,2529),
    (880,1755173484039214168610010517238182830138449892981879265113531308977897472,2532),
    (881,319613676452557390889514320486848444777841776757610352906737324596117504,2535),
    (882,940773335669890356938749060701455736441939463041639527675407017949061120,2538),
    (883,165060562947156014821149951552216965456455837109219623115321565184,2541),
    (884,940778449898995292252843133685500956654616098344917652257107240103878656,2544),
    (885,319624023388082462351975311090701007651568146825025758300074279300513792,2547),
    (886,1630957362866855902876457460774066874650293210870480253178492877020135424,2550),
    (887,692324006399662161144907971289557767346967044460905847056465249400832000,2553),
    (888,7246028687695187982539621513017063368402520930912291113568783361650803594084352,2556)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit889 (n : ℕ) (hl : 889 ≤ n) (hu : n < 901) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 889 12 [
    (889,761345570441805301180417338079303076724651879558091536027547976595447808,2559),
    (890,940793703729652479873270208333353211368722650789749430504457935591956480,2562),
    (891,361049436042887442938023594983987806045980332495500540724520120316100608,2565),
    (892,1009815297388069432158047068168700319900954081341915899177337726926323712,2568),
    (893,2267025652167276163675915675903097817243040806456660326440201345547521835884544,2571),
    (894,982213317622828143509295987346081299163907537379722768351689055820259328,2574),
    (895,1282808864286185366210416389410700715026642103254826435440775095936628689084416,2577),
    (896,982218520708562448632304313120745175045630533902996600375009888685965312,2580),
    (897,361064749110630602504555418170505940659160064531486014793405611890769920,2583),
    (898,4409224661332918794626743719964967716167650761479610706559167353746898807603200,2586),
    (899,361069833721411466160535024997723184793398381372303069107825345901010944,2589),
    (900,1479154249184467836706230940520683412065622972319673886546128896342753280,2592)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit901 (n : ℕ) (hl : 901 ≤ n) (hu : n < 913) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 901 12 [
    (901,512913357714296301132312282635063810472447206306328351141277440378912768,2595),
    (902,1976085337334525831987710735453895786453911030181626155575117001056673792,2598),
    (903,361079765988864574233480449657519832036557081017000787954418604895666176,2601),
    (904,4409287025534813354859656340302325837555156737559049712388460329205282833801216,2604),
    (905,361084880218240994014486233293843260591519541545943344639771526304759808,2607),
    (906,1106475111431766763453025888083086574628372599730123907663543924658626560,2610),
    (907,1282937071163541375848027148525640311379157223940692792792053686447371796652032,2613),
    (908,1976100265356324239070983339362382936612128955807229262417392268737232896,2616),
    (909,361095167915179082643931587952420712836200299909592611639153475353329664,2619),
    (910,1134092315408041023865321249039018695628603644137357143566506557912858624,2622),
    (911,719991872106849242394299140839709045524059159644189895836877756670836736,2625),
    (912,982258782924572577506304929361994054599442546256975644251918883300745216,2628)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit913 (n : ℕ) (hl : 913 ≤ n) (hu : n < 925) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 913 12 [
    (913,761406467285337725430610442267136978292410560189210129156327507419947008,2631),
    (914,339502502271307828634331274920483319595898638529190382708663975936,2634),
    (915,361110007079301412891316456905014595192440585143618729961902369606680576,2637),
    (916,1009875986901234448959178666081894842130290833151940503141236096641310720,2640),
    (917,2035692089942176467036338127008489005244203516637768291858128353072738610790400,2643),
    (918,293430512815733622849335867675298436396963142210483375560721088512,2646),
    (919,1804128685756931661022539744363278563301227185879214639588873475992689655906304,2649),
    (920,1520616287517612383165049377159885145319435207923606024037804368815218688,2652),
    (921,361125468244865138888114452574538538384713979515314708601644927352029184,2655),
    (922,2003743468338596255498002214308861947516963585746908727768245069991723008,2658),
    (923,86100173655408677878640618399248003377850449294760889128616910848,2661),
    (924,1713875423589681203513355694832195533218938019717047516788018107520286720,2664)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit925 (n : ℕ) (hl : 925 ≤ n) (hu : n < 937) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 925 12 [
    (925,720026408022513839048587342735919556991706429596673053385919966317060096,2667),
    (926,1713880093533207695853019714001756927818109634928144387447028671796453376,2670),
    (927,720032256160653181050419531163913111079981935765285533704633232384483328,2673),
    (928,1962348300020605458824464442429244370635393259625891878332552459569823744,2676),
    (929,844268538059696808731069362391808069884400269646596952477673580745277440,2679),
    (930,968501864633408388698708334151361653154995019072610785593790026612441088,2682),
    (931,347347003697792794337355871265906759190365310781400920830156621044375552,2685),
    (932,1092738353866974081295674618691940603749930449740506058138677086651727872,2688),
    (933,844278914614656214469149107838134908990516789772082825383225409682653184,2691),
    (934,968511062992577988394164145259728398611677963334259398887248072005885952,2694),
    (935,844283910367059535284612636580862341230042571962491584320471447011377152,2697),
    (936,1465442677717845868163961058102260231875389353564993949330405392396673024,2700)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit937 (n : ℕ) (hl : 937 ≤ n) (hu : n < 949) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 937 12 [
    (937,720056471397633832563918749414080581675796255863241507984104633557180416,2703),
    (938,1465447821566748424782020732713752038999695249326660640555327422594408448,2706),
    (939,595831240722492099080219788089076214244062484558331070925821167888588800,2709),
    (940,1216989096451443514171414703319257203187464287054268214407597254615998464,2712),
    (941,347373160657068829592150600714507152530649812821867601428156105808683008,2715),
    (942,1092763688059952352052702704305825004911032609984391176292862039870226432,2718),
    (943,720071547515208824636677530150827479962149854916030043291137749965234176,2721),
    (944,1092768743052211414976248493213036561706440055422918162712736579718070272,2724),
    (945,844308112454960473944629874997800692087609113184218961066676218100727808,2727),
    (946,968541185606263780481402982206309175560783063217668610937094407681638400,2730),
    (947,720082924548783953916587311528974936878314296040235824272981103558688768,2733),
    (948,1962398537301442465437712661823778130494557556907125085479021590647799808,2736)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit949 (n : ℕ) (hl : 949 ≤ n) (hu : n < 961) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 949 12 [
    (949,347392528236503150564425419624576577221981324476214229165104921412124672,2739),
    (950,1713940213699917462844961894150263187604051958394555776820155110740951040,2742),
    (951,347397540458422320883930773102648416320151663144051469660304904528371712,2745),
    (952,968556587532063566611660431127688815775307514547237899782646681859604480,2748),
    (953,347402802783977059120314973699805444978576828926623710022772596632846336,2751),
    (954,968561451658699688358117374651268360919503236073936742008025096649744384,2754),
    (955,347407870926542218964044780663001204274411791816484083581253339858452480,2757),
    (956,1341261135186828892723716249595050715885879381119019375323777310078394368,2760),
    (957,471644198911988311070762950510529336090874709849079571238064531375546368,2763),
    (958,1341265818280954153097129382659926759039893791634549516191138326354419712,2766),
    (959,471649520476158280152685175984813089666159026476229022653494078401241088,2769),
    (960,1838196656327863053441596441608992104266358230470139481157906032509526016,2772)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit961 (n : ℕ) (hl : 961 ≤ n) (hu : n < 973) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 961 12 [
    (961,802938117027044152499821035052128158166647746893938358718318573413064704,2775),
    (962,1713970306696300781475637435583009344709897982211537601747168429013893120,2778),
    (963,471659334267734427597831931674755437836551011035068158302819885811613696,2781),
    (964,1589744059032878339084118064168394103903992137665582966996940287882960896,2784),
    (965,844358780842474527602864470002011246698068351209057110627594331134631936,2787),
    (966,968591900082555390836840037545574645811750209393675721909953867190902784,2790),
    (967,347437963882180860936011810981592926170411792741933780011356134696271872,2793),
    (968,6320538556285775189261857449727072180064620115685301368922088584367526539018240,2796),
    (969,1630973573884303664219995768122422514768819632807157002994073448389078304792576,2799),
    (970,968602141652899509253945455316029748952350437628963945962717830822780928,2802),
    (971,485483040282445942251471510115110971622184974500202344012111715496828928,2805),
    (972,1603568709619847906046661878266254133821473190132474717411728624192356352,2808)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit973 (n : ℕ) (hl : 973 ≤ n) (hu : n < 985) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 973 12 [
    (973,692540587713505485635792679118247430648431845199584652036293444938317824,2811),
    (974,1603573586896561009836228931858757760513377464605893653858152643199311872,2814),
    (975,858188558772004607622442491793059886156746196791599888892420961734287360,2817),
    (976,968617365864953294981284331779052656705402467803030684367053501399359488,2820),
    (977,858193524905216831336343521100054798450000955469322265877176720107970560,2823),
    (978,1852046743076274777245232623543011202743735892710038853271158309006745600,2826),
    (979,720162744652562293147748067599209293345154558590722690723252571608621056,2829),
    (980,1230893491459349940583908690068246524226671740365528009232695853207543808,2832),
    (981,361277690585900766214784018782447037236033240704009888762550553137954816,2835),
    (982,968632264264413423275344090622057403636138238580105338387909410736594944,2838),
    (983,609745584440912695506853584635247012296257278025719765061745401972006912,2841),
    (984,982441542547598212821203409303522929086967057849164999301856919621787648,2844)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit985 (n : ℕ) (hl : 985 ≤ n) (hu : n < 997) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 985 12 [
    (985,347483636516920455137863860545900783110852704204152542243391657089236992,2847),
    (986,982446686396056664545174246473307098320544482650605352446542300230836224,2850),
    (987,361292026225621494524397748024538229278693067394094158544591241366470656,2853),
    (988,1838267468933266856732828641366563420097505734213518755771139140912029696,2856),
    (989,858223765995568929481988476825421168649518272550402049133345710229192704,2859),
    (990,1106688378715325276575011854849294312282535197130156264074492590298521600,2862),
    (991,347498653392907223891038359410018983460250984354782001448350087580508160,2865),
    (992,1852081979921683840971710525016707339224611636287490357264350207229665280,2868),
    (993,1457536511654812915548559099388206931154482024476149833015012236882226608349184,2871),
    (994,346132672938383769475401831504717405036960673092252885836032516096,2874),
    (995,582168116169151276199297416357295279397002029736506280623876380545761280,2877),
    (996,6147145016489056121951326682162803739154007715686009282030234517165378665791488,2880)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit997 (n : ℕ) (hl : 997 ≤ n) (hu : n < 1009) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 997 12 [
    (997,319906836271619889076293149161175611068868958961029083829659485855989760,2883),
    (998,1576026596667385023012055166734662033641466942953916633660443864213438464,2886),
    (999,333715357666276914649743583424362748514681731866268082825547938917474304,2889),
    (1000,513164353175390421731237981331739422803284014477199674879507402888257536,2893),
    (1001,789238284575762792305329552639083512673198344557440272158713957883248640,2897),
    (1002,789241713807669046055121359052470195423954942202339646631681501507444736,2901),
    (1003,761637450118532940624450635766790844510544063572005182839641972828545024,2905),
    (1004,678820337868211754588366591303788664894653840449809619849832104658075648,2909),
    (1005,540789044162442514276079426778148963073602426738436502659306195721912320,2913),
    (1006,692630744897641476064469376433559777547277902886940917525916280654176256,2917),
    (1007,789258652635233030624997011109428290237304555156595298528019584213958656,2921),
    (1008,789262022629334584779839351362449775272130232614781399325271338217119744,2925)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1009 (n : ℕ) (hl : 1009 ≤ n) (hu : n < 1021) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1009 12 [
    (1009,761657521987542224878681895181839280061923733578480126590840035686940672,2929),
    (1010,789268703379789488184859019670260792481404280695016124845469226433224704,2933),
    (1011,789272014134634763070959176669690597979911031688271022669670134403719168,2937),
    (1012,761667809685734949036027709105272059873210271829446002875876462549098496,2941),
    (1013,789278754122837871666303066074449564424462800606399578179324172375703552,2945),
    (1014,789282035260144497344710006677824286552328601537830699043492216608743424,2949),
    (1015,885909324290088450625987354191657552780603772422015749970767679213805568,2953),
    (1016,665057548339367624881304130631416037226280564516251701097997013511962624,2957),
    (1017,789292056385308991332245067488536707811100952877102208202363581824925696,2961),
    (1018,761687911171817592335183904516525632331624275964558852636366038411214848,2965),
    (1019,789298974088096093131573185711640742907492168449394795744612801827610624,2969),
    (1020,3715845932569109228779525971334958866357100962130813771920148783796734373715968,2973)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1021 (n : ℕ) (hl : 1021 ≤ n) (hu : n < 1033) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1021 12 [
    (1021,885929514635334059686567490960370483572853420926192903324070355681804288,2977),
    (1022,789309291403714478821580436595488943807788491317100405750563508985356288,2981),
    (1023,789312365206995715263534367496188963830868424583809492924507579841814528,2985),
    (1024,761708190375620426456599297540216192347575591838062674844901161111625728,2989),
    (1025,789319016338009222513365908004619808170363829269458829565646885605507072,2993),
    (1026,789322564046680646707569213202164325513524630886818519364653800791080960,2997),
    (1027,513255313395995018254136081384496202987701685751198428729338630479634432,3001),
    (1028,789329392891756362975431803765912281537125386140933631915248034379251712,3005),
    (1029,789332940600420725431866402359063226900389880547801512230178309244616704,3009),
    (1030,1921205908008544190444456456261653517496478417648942377351044991626787778797568,3013),
    (1031,15828856652621566625187988102998793304183595062270824740876552594461928038421750317056,3017),
    (1032,1284379315581340652235234147525404651519760454000972211210291466313050402586624,3021)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1033 (n : ℕ) (hl : 1033 ≤ n) (hu : n < 1045) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1033 12 [
    (1033,1921249057740332396978619438925733991306462506232996431942957906613923830513664,3025),
    (1034,761741538197220538550472419962364593620618192040815532960880403858202624,3029),
    (1035,2558138193787266659346418003848787781877387930221811197842020568967699088785408,3033),
    (1036,1921291462078371301506314083048891909333787641892753149263686364121484821061632,3037),
    (1037,513289075886407007236656605327299520573471154734871324790252451517980672,3041),
    (1038,761755018173387441511372314409514748658173235433351113463669445802950656,3045),
    (1039,1400270086012457764240793284606270853095372909096471783912811331058636356796416,3049),
    (1040,761762143209692272067023541126174916944483929722358368947812238239899648,3053),
    (1041,761765276251208189470285413576991175971971281750662977989687980683722752,3057),
    (1042,1400311123802590719998738139734166455491959562808274681951340097476173132595200,3061),
    (1043,1342429351956662343069223374255918829557332644851940006312281597650839727316992,3065),
    (1044,3426705441110332890236415095181837636778620956813567320181480429527943486734336,3069)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1045 (n : ℕ) (hl : 1045 ≤ n) (hu : n < 1057) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1045 12 [
    (1045,761778930634547104210856821924272557060987694966816323115974799157944320,3073),
    (1046,761781948506209233638209196590813841574997889387773394956332759899504640,3077),
    (1047,761785585072486117330834137269669442402106230125026928560062834395750400,3081),
    (1048,1400397174794962519963028743349744678267801288781926805151374798752847034163200,3085),
    (1049,1342519378361314453918283453600762292973532309637785879716192010591275517583360,3089),
    (1050,1342533264671890393582504643530188003927142249300195322746658904600355153756160,3093),
    (1051,1689922742178554061267057558576140584297063443388624305618795473446556743786496,3097),
    (1052,1342557807290117232193533007903857982760533513241615847361294218285002817011712,3101),
    (1053,1342576041710116350455832314778372755202482441381104442628865128322215182827520,3105),
    (1054,761808934769487299339141539262830756836715529587947018981260816647569408,3109),
    (1055,1342600211633151889541975450601793857722056751834486242890841000814438116352000,3113),
    (1056,1342617576428852745666038552909049125476857329930993362761789672955088461750272,3117)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1057 (n : ℕ) (hl : 1057 ≤ n) (hu : n < 1069) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1057 12 [
    (1057,761819192847258615021056480052893171864552027848256084917708216926183424,3121),
    (1058,3426902582633185593260029090822224508271728996129772564680902251161528920227840,3125),
    (1059,1342660353460957425198520016493647021814129106568192765487025878921764666376192,3129),
    (1060,2153218919658048443518869272164467560533565791755711755960229461311328678428672,3133),
    (1061,1342685020309999795149187678006349421751010874157506030270425548165429512986624,3137),
    (1062,1342702509332817089115006259170334831292207963354580770456543297974614005964800,3141),
    (1063,2153260081683726113857453259540573853084563588838814023332333116869229685628928,3145),
    (1064,1342727051953854450320470295756078036095419196284904491373122725983643385446400,3149),
    (1065,2384869989866099960675525984740054171551984436756452971387184575712465951440896,3153),
    (1066,2153302610256480397306765431326562442981145981198580751406169751554264192901120,3157),
    (1067,1342770325913381094298593876314404645716831846707065930807025205030775738679296,3161),
    (1068,2384915872691126492516726251006694166535291309805988070593720949342399982223360,3165)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1069 (n : ℕ) (hl : 1069 ≤ n) (hu : n < 1081) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1069 12 [
    (1069,2153345263055436218078086420597224354852180672042574320019070804142572953829376,3169),
    (1070,2384941160692755697540888224098642923165714875961049944066448356483305566158848,3173),
    (1071,2384954550079279665423565263743204110470644274170563836191517903404518515703808,3177),
    (1072,2674451696271913314058758936345187874801068477842515924778519298636157727326208,3181),
    (1073,2384982322710804807884706140770953860250281839814523708532606639979790457905152,3185),
    (1074,2384998072503300553872692343015563439734173082225448911333082296818892435144704,3189),
    (1075,2674495094461603871143451427485388850348500802721907357260674660590526741094400,3193),
    (1076,2385024851289117607032717613534222815519661231778428492179464007210443953856512,3197),
    (1077,2385039234528622795663938262412136833084328143717751783173715387707337420382208,3201),
    (1078,1342924621299927760962293533302735063944093149229087468964653883191276761513984,3205),
    (1079,1864002978289190211445020809886092365689416380293133840237636611210530130001920,3209),
    (1080,3427211187392768289340046478669189525471899733572109483370132783648546788261888,3213)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1081 (n : ℕ) (hl : 1081 ≤ n) (hu : n < 1093) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1081 12 [
    (1081,1342966652945141601770398957090602013501105208675611616736273902184452325498880,3217),
    (1082,2385109784198196178603469757728373986819927418449435658030938402799661522927616,3221),
    (1083,2906188569012660424586093763068685798499111409282399094958790583086853021949952,3225),
    (1084,1343012425327867909799109330964550494788510301055992072114036404194568085323776,3229),
    (1085,3427282233988167500067327172973934075339114878542791606329303698807046697164800,3233),
    (1086,3427294753755892483183983906198837934227719532957045633349806660919692960129024,3237),
    (1087,1343055078136992949925755738779477283113830780142044850294032091856592776044544,3241),
    (1088,2906258745981131855602594637873326248171456461680682809423260922658547368321024,3245),
    (1089,12189808180056986391373298817610530964920293970667102889049215017468848175636462174208,3249),
    (1090,1343095480967873844580742064753993962849026579114530344643213654746394910261248,3253),
    (1091,2906306243810604208453134820444354594772251588573133286258338169359095181025280,3257),
    (1092,2906315657790847376918780883183151788831222328989348801606021353728958360649728,3261)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1093 (n : ℕ) (hl : 1093 ≤ n) (hu : n < 1105) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1093 12 [
    (1093,1343139762578236903951098613372932649762374118580216032134607998472929514545152,3265),
    (1094,2906348399683941536688484256014404422693071014193732508208845179783700253065216,3269),
    (1095,2906361789075165066312660926342518541763646973131297110643942483347866894336000,3273),
    (1096,761950448218609972824732330690227354501224417129648367928281149433249792,3277),
    (1097,2906389313242669870764016456510538969146788670634257213232512361028857467781120,3281),
    (1098,2906400714934493232637333150886113223015880786236690652303628492870555496103936,3285),
    (1099,1285328457802542339438342332632727301699224980357168809341104956479515860779008,3289),
    (1100,2327472085696763573146881046636124394884267548696206263398677497359606378389504,3293),
    (1101,2906447467370956761058691254128768041989987053031557331142568007273920429400064,3297),
    (1102,2385397145274035278845854855464619544181775977090122628511647462895506436440064,3301),
    (1103,2906475240011884318301476591283387901937491497545740038280948431631173827149824,3305),
    (1104,2906489499014074229455442528792595352393983410190986326830522143374757023424512,3309)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1105 (n : ℕ) (hl : 1105 ≤ n) (hu : n < 1117) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1105 12 [
    (1105,1343309379926667099806872206921005646926395583893325796910645418010697103769600,3313),
    (1106,2906513047783456646909619665485256441974556368533236499557349277552372884045824,3317),
    (1107,2906530909503772237740256118911290697032367943315347856844222450370818153226240,3321),
    (1108,1343349534305595788376479186884116993668076454129425364860123655330347119550464,3325),
    (1109,2906556445971817636995415979486298849824315150460571807375255929601915460165632,3329),
    (1110,6120196041112415978610992527357296796812532960372778447313895865336057995802004176896,3333),
    (1111,1343391690181763384873340940569579998856894656876768311044495906912665506635776,3337),
    (1112,458328759673508737061878378622071244725221235173205942561002034626887680,3341),
    (1113,2906612363920719331789308907400278025804232197751795492681014886231549749387264,3345),
    (1114,1343434591448642680464413179115705254321694043894675615126940148011766901227520,3349),
    (1115,2906644857346097349058847287713779029666853304523332588188111294146090919043072,3353),
    (1116,5392067535831003244328184146464061612693289906008324349963527697601350162002859696128,3357)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1117 (n : ℕ) (hl : 1117 ≤ n) (hu : n < 1129) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1117 12 [
    (1117,3427737845874788925697467611647875417860324228435887268837224152275306710564864,3361),
    (1118,2906683162055201630528053472713345635150025117600252268651028973673534745903104,3365),
    (1119,2906701769163471055322490990171399681560329290523481661839396091997749583814656,3369),
    (1120,1343521898555272269655565082011778110755008057620011238267319493408921347317760,3373),
    (1121,1343531864767075304329986184821669552857187398890526439293465244309778752184320,3377),
    (1122,1343545875312277765516725467943072643664674408499207797585909785753325297917952,3381),
    (1123,5392465744300004991122043609047913373378352472706080662730971893013892269346504032256,3385),
    (1124,610206602320767304722036395445913365168975963194429523565552877952999424,3389),
    (1125,2906782105643314795705276269718152680834976924193456900737103337237122346844160,3393),
    (1126,610213997229742067977989335355084786011147692624563191398980030438727680,3397),
    (1127,2906809878278891171768289086457549026837407904349006741933048940410691432079360,3401),
    (1128,2906824758440704096194521682216397448662422048532501580393601013565815299923968,3405)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1129 (n : ℕ) (hl : 1129 ≤ n) (hu : n < 1141) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1129 12 [
    (1129,3138426701931261360016994401945263145497064052970392928850039610689833423798272,3409),
    (1130,2906853276470266725498493055727603395111569578454116964713939684184695901609984,3413),
    (1131,2906866417396936772769287521987868687734954072532721197611504831772750378115072,3417),
    (1132,555019835030864926295591512876210027972064716234498750141892845690855424,3421),
    (1133,2906898538130997011455751637438299834698206489744571226096230363798498506825728,3425),
    (1134,2906913542529210312473065775539792671919067732780498136498624656229913357131776,3429),
    (1135,3138511759073696125269568207880894603336676641909258009746686619071634048139264,3433),
    (1136,2906937712450001382116633621340937645166398786977550968174823602672860941230080,3437),
    (1137,2906952468390697379635295053596815154463846361046114038176633499389382560522240,3441),
    (1138,3138553293803401454972278319087983578748555097801537632137822571864879815729152,3445),
    (1139,2906979495637638681917195378746782017299301493393314755767709554718076525961216,3449),
    (1140,2906993878875518112489888104422247121633863283377813376779346684069731382263808,3453)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1141 (n : ℕ) (hl : 1141 ≤ n) (hu : n < 1153) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1141 12 [
    (1141,10007379377866939311611690130242716057090349820051230093954916093376350047077692841984,3457),
    (1142,2907022521132967275697824513386708178379504551747474499107425150394936892678144,3461),
    (1143,2907037028608932077153196540813421512580709662918000557889928020210683069497344,3465),
    (1144,513649691555979623197796679001888481328929273515988775674948444610215936,3469),
    (1145,2907068652415511109994893694252449369376052382925759324954730186674346411024384,3473),
    (1146,2907082414502692743133081045745266741009338020760509514177544634234800694140928,3477),
    (1147,3775534982101165964570779481231948573044383670590832851601560623397660346376192,3481),
    (1148,3370278902977043984109466579629534890913996850373335160020779629404920714903552,3485),
    (1149,3370293658910614946429636794985076315768872778877633568516238892727599354208256,3489),
    (1150,513669674568595713622845830601413115711406981140032795778076906906279936,3493),
    (1151,2328193373800902585818685217787678019334736607096462701042194040457054797668352,3497),
    (1152,2328203188087251904930835857406682872471407007606640402410802027594214701907968,3501)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1153 (n : ℕ) (hl : 1153 ≤ n) (hu : n < 1165) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1153 12 [
    (1153,513680051121081156446220754471989771190978753334588372424054193156268032,3505),
    (1154,2328232575728429245659459428927874044521174586652241023218753558976946420883456,3509),
    (1155,2328246710509972844519179488638538118741099220989509611830998528639039768305664,3513),
    (1156,513690072246654446482608940400945900185885588780390582708658762911735808,3517),
    (1157,2328274358912726171229843922791685250149186216392262499227404028275106316263424,3521),
    (1158,2328288369461298626891625019893744501723378234149004718448768128524370224201728,3525),
    (1159,762162843379161763751142057430526091327793061493893374504381406717526016,3529),
    (1160,2328316887483736219777778682034582780171443327756380551161121198483787544059904,3533),
    (1161,2328330152643762459137579839670564389348959912725652531966569214632022078029824,3537),
    (1162,3659953051326272681068635158190658758862903525558164100576694866198466053095424,3541),
    (1163,2328358919129098155890116766376348528610533036890761458378247209986331054080000,3545),
    (1164,2328372681214476317273992565223626299564899983971556971834305537752162169004032,3549)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1165 (n : ℕ) (hl : 1165 ≤ n) (hu : n < 1177) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1165 12 [
    (1165,762183270676704262987674006753704897648864801618962090367999533629947904,3553),
    (1166,2328400826543144326974520810031695720773787554917918562725086592830623684100096,3557),
    (1167,2328414837091479829648930434406508055353218655234508825906869082756865320943616,3561),
    (1168,3660039599233797565167319882261480261737301383588149731043366512949677676683264,3565),
    (1169,2328444845891306044197848763671434491801662614260567642306230870707977946292224,3569),
    (1170,499933571914826351582421968643056948201891275224848331520024557002776576,3573),
    (1171,762203490639967934917824012108320384233554736191856339939036336298508288,3577),
    (1172,499940430378201815915209329155711921869944803017516271244666916739170304,3581),
    (1173,499943622659009322025467992225278308832857038295785072998527163100315648,3585),
    (1174,762213452526911871206138899443360467355494377379906130266613371470987264,3589),
    (1175,375719313452407646597841122648843943503698522939036680791905662006263808,3593),
    (1176,499954147308237237945408285211884022712403351278675576399301682418221056,3597)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1177 (n : ℕ) (hl : 1177 ≤ n) (hu : n < 1189) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1177 12 [
    (1177,762223621747113036170889267473111046282125534751523233568421615562883072,3601),
    (1178,499960709583576279778531504648902822973449870532838263392707710726832128,3605),
    (1179,2907546294787829509724208164831775084962555192075016352338838709310265099485184,3609),
    (1180,762233820586748535332875023162111574309091597817272685728276053291507712,3613),
    (1181,1402279985485151072984427585236673055228832318082033049559809416166081802240000,3617),
    (1182,3776027960272320179141538800225014300639719729154979132961346296304984895242240,3621),
    (1183,2039162564814943262748406314525753853770675937517184812608667685644712167776256,3625),
    (1184,3776057969068865256405016941629946635979833684402007867241324357113914186776576,3629),
    (1185,3776070364611984842437859375180614050804634113443803985697717268778495657992192,3633),
    (1186,762253773980324964496924766675912272119591983298233878368483715071197184,3637),
    (1187,3776098509937134762978976227768945298432802232259129226252409234778660624646144,3641),
    (1188,3776112893179832230803702450415506509624047435934107824643628435374703934939136,3645)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1189 (n : ℕ) (hl : 1189 ≤ n) (hu : n < 1201) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1189 12 [
    (1189,3023478806684799271968220190551000013472103561722778232339012177925862356582400,3649),
    (1190,3776141783895302220502684418943169652697683354701484542408853761514373511200768,3653),
    (1191,3776155173291225312453700161018389997561765423784983189518749785713406292983808,3657),
    (1192,3023520714095564307345874907748217174855529146947435680502464381796090936836096,3661),
    (1193,3255119910898478246996570979210427622236427289697973302709003579303194074906624,3665),
    (1194,2213004372922125585230494695767725136358735964713293608247901956917038278000640,3669),
    (1195,3023563118437032443545216694829319696899774754809684454755735055402034533326848,3673),
    (1196,3255163184857945653973464092831640896184671700270843168054866245937307916378112,3677),
    (1197,3255176201561784158876705560180773502320374216518709008266735449403216083189760,3681),
    (1198,1518309508544789886368851217056523789362528436565523547513769107904691824254976,3685),
    (1199,3255205216503248352817010796512840843804638490664494025327752987118615248289792,3689),
    (1200,3255218481664959589949848455009232187209354255488868500632910471317119648079872,3693)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1201 (n : ℕ) (hl : 1201 ≤ n) (hu : n < 1213) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1201 12 [
    (1201,472431026718741486525167278005515140207387823565553325183040373115289600,3697),
    (1202,3776310655861570761156767900918153825054390032642318458785922215807472758398976,3701),
    (1203,3255261010232481168462774406742389557223575262854702463967012383490793951805440,3705),
    (1204,472441403272566306010274785293032084322057509608278197793044359836868608,3709),
    (1205,3255290273640716984025644444856621036423653543926828686048698233109223679393792,3713),
    (1206,3255303538805176214960288763295017717930320876041395845646318699381804426452992,3717),
    (1207,2271088062316610378948824920615892116977186201729991105801504423942828132876288,3721),
    (1208,3255330938743613012002072066987396747641778591690187442710100194062218619338752,3725),
    (1209,3255345073521460807174882368752629753521365921151863291528353122810420288569344,3729),
    (1210,2271131957429266875329013252897607385131340906989569685078921927713813378252800,3733),
    (1211,3255374833855167019877688613240117689006062193117162031672568896919402094551040,3737),
    (1212,1692194645843619622759910415839832199511289442872252477917959500844701254696960,3741)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1213 (n : ℕ) (hl : 1213 ≤ n) (hu : n < 1225) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1213 12 [
    (1213,1750109890906274248554741382598730102145286689775837196235701753525073403912192,3745),
    (1214,3255416865499021674548372641466450097771203314262251702877304225500889035743232,3749),
    (1215,3255430379124812487939800085351472825276075160066396583126109651680374992953344,3753),
    (1216,472481547010993671676741660407840071676222525914418849210253151029583872,3757),
    (1217,3255458151757285440751334708977417730813923336654931527817664914129074218098688,3761),
    (1218,2213343731860707917181310428356980098694098259569316669699551000277633233608704,3765),
    (1219,1750193457279087175743811913322166638171622317716657037326119683872451838746624,3769),
    (1220,2213372001424032067824567037772351944000327351465246370040696072928786404286464,3773),
    (1221,3255514939336573768548774041440389839260565950463572376555142262504067305357312,3777),
    (1222,1750235613165292348383962170574288710263873419036833108048349989190296184512512,3781),
    (1223,3255544699673413021978151952719173262185325746697953958138929670385687798652928,3785),
    (1224,582936524212558596637337271455516875783907003590717610973527988316340224,3789)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1225 (n : ℕ) (hl : 1225 ≤ n) (hu : n < 1237) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1225 12 [
    (1225,2792407317556893793643114370237814500331289794338564795636250565525950124048384,3793),
    (1226,582943145724440639954548628948092223816826086231049016042391470045028352,3797),
    (1227,582946782288335363131899302430260361643596443470525059588998658880479232,3801),
    (1228,2271385071877858263358283533627150138573911903437725692072244602754630083633152,3805),
    (1229,582953611132713536489620844320089185883227345641955307059611188028817408,3809),
    (1230,582956981128837887177800240109546297606556821182309628477213885870907392,3813),
    (1231,1750362701947560154830948040547085285898899093387639132331526161692738959499264,3817),
    (1232,582963395307625121639468325640316643712149698866414217983126323459383296,3821),
    (1233,582967002254354683286784418741349920400477677819099450210870189095763968,3825),
    (1234,3197802840123931334842880813781034623316223451675430176196180964804715245723648,3829),
    (1235,582973564528545014850385112242432011173907744630221769587460463423053824,3833),
    (1236,3371520113165556803412688167373354649576538551926416689932676334712035626991616,3837)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1237 (n : ℕ) (hl : 1237 ≤ n) (hu : n < 1249) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1237 12 [
    (1237,693408397414754053964469599066993624106816794958768224976978314736771072,3841),
    (1238,2908379252799953789028942233531256312173651835725108060670453210163347550724096,3845),
    (1239,582987074123011665424617400631087718668531194298682739389562642382946304,3849),
    (1240,3718956508898938520718327209656077889772401700249861210820415546741571783360512,3853),
    (1241,582993843729119849222917792081588622603797262420107932841374772183810048,3857),
    (1242,582997272962661288252018861046687207747285202627847274159260048810467328,3861),
    (1243,693428410045958639517769449292983397671136452421453552674716379759124480,3865),
    (1244,583004101809414560356940275835466108484808865495962334175868211394625536,3869),
    (1245,2271625487408618802010903681254263407923977694631730378725751935652180636434432,3873),
    (1246,3719037107509804024732688798445161007444218173747399293580896290624495132966912,3877),
    (1247,2792717910083293049283818589013300406322885510775157195484509196930519648067584,3881),
    (1248,2792732169091452852959233168704559542833988016134802019313673005628917656289280,3885)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1249 (n : ℕ) (hl : 1249 ≤ n) (hu : n < 1261) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1249 12 [
    (1249,3719078890688749768587393332270807991564826540496735801043028931951959481647104,3889),
    (1250,3313824591758057543824939861516394008485040664747937452304902779369789373702144,3893),
    (1251,2792774324968041698079799558631937867896424771250124148381507324244180458356736,3897),
    (1252,693458828849675403566273200877116417419669789080518583029734870302236672,3901),
    (1253,2792802967225490861809519531908706299686414651709000606934787285941492898512896,3905),
    (1254,2792816977769186042005770812719154986517901016203951421664582850516687048925184,3909),
    (1255,2966515878494400576076510267994115903538663916424175873693535605676266731610112,3913),
    (1256,2792845371558445158606237688653370725991389527020903940951015850330951235518464,3917),
    (1257,2792860375953229224989897831638697602090407308124225346669516948440556956770304,3921),
    (1258,2966557910139792131242633139195031563677053999138169174836434787833574554877952,3925),
    (1259,3313952798628347760509022991873715126112352468886656859548714120862954061627392,3929),
    (1260,3313965566857404324355475445679061436089185745964983794372075103337288066342912,3933)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1261 (n : ℕ) (hl : 1261 ≤ n) (hu : n < 1273) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1261 12 [
    (1261,2966600438708969086994983654015198286214366406417148498183837211300863845335040,3937),
    (1262,2792930925621236090452432460699029129876024454005115900514803533450002756681728,3941),
    (1263,2792943693862354205939110656617395994920778589655759544847794576074418134827008,3945),
    (1264,2966644209596036173311443309577599648253164928988059755329019835553852621488128,3949),
    (1265,3314038104224811357991789939686245669478509273529315055530562276483899787976704,3953),
    (1266,2271922814708342237025967529864040552237989003935477968093552841965058096447488,3957),
    (1267,2966686117008308489630153953751631428222487126075687228754600811565008875503616,3961),
    (1268,2271950338884597834769650767942459855065067740283949436433107833309488344612864,3965),
    (1269,2271965840205178111423596552529875506785956599858536855780072075293609990021120,3969),
    (1270,2966728397118401621347552480090287252091995265329911366269094825121000834727936,3973),
    (1271,3835186941781486261957620333386489103990414314851351797384497640542880024346624,3977),
    (1272,3835199958469952461721799383829087728385185903899091816584717276388377942597632,3981)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1273 (n : ℕ) (hl : 1273 ≤ n) (hu : n < 1285) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1273 12 [
    (1273,2966771174148821302620522475118860667973129086691238683288339374863251124338688,3985),
    (1274,3314164696087019187093841833336732253456575601661218236081097060528608768942080,3989),
    (1275,3835242735512433692978624722452762183674654945894842369490009378041360980819968,3993),
    (1276,2966812211944246203015238682538901071662359821259248416726304810633522837839872,3997),
    (1277,3314207348879057305846221803481056319606403652737860727892709506339999047548928,4001),
    (1278,3314220365574470827049552198155092471787792474308748110405434981201990466527232,4005),
    (1279,2966854740517207819270612692187787143209381793688475924615438471227681313816576,4009),
    (1280,3314249753218810828390247874018509190782321693366219052551389085487646840152064,4013),
    (1281,3314263887998699049150580612857708765253842278327797362636786516572532814454784,4017),
    (1282,2966896772160795901427788345157736763129681781806893782101251459846530185297920,4021),
    (1283,3314292406029887435272568620088826274493026523126088205130258237742945852047360,4025),
    (1284,2272176246884953631751320927287085588301963373322404066707534186666403617169408,4029)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1285 (n : ℕ) (hl : 1285 ≤ n) (hu : n < 1297) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1285 12 [
    (1285,693570157129693745227478823095223719268605642167673195003057185273585664,4033),
    (1286,3835398093842919914621755628948299929693001949030393056127269338359751896817664,4037),
    (1287,3835411731703870393794555980230130887070860709897118113121995080888196910727168,4041),
    (1288,693580030159053406861023465371893546609828654156620352273048195637764096,4045),
    (1289,3835440622403553410268388643227320307289904426512283481256817874899046882754560,4049),
    (1290,3314389734470201757389205321130421748148835946082492765753457503958998068723712,4053),
    (1291,445127478989337409875773232793468953887620180701483592385920043636146176,4057),
    (1292,3835482778294125756070447145350195733557244311616048088315685813087669171331072,4061),
    (1293,3835497285757999388791049620470909250676808176491541510112983190323749513715712,4065),
    (1294,445137559353145380784423031375253158719946502176107365587859709034070016,4069),
    (1295,3835525182625306196924515612139470817502622649685038421259871738210276453826560,4073),
    (1296,3835538944710921309378892865693206942847452434771843214422437450295499580284928,4077)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1297 (n : ℕ) (hl : 1297 ≤ n) (hu : n < 1309) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1297 12 [
    (1297,445147906288127483278826333424343293966043577068448652437647623749091328,4081),
    (1298,3835567959657588591033928652873599738224784793958169643534851849222366348066816,4085),
    (1299,3835582218673877187201325175383884273161555003098505997452372286519121798111232,4089),
    (1300,445157838555665332337817039383065665239017912522993683164215236011057152,4093),
    (1301,3835610115532788628722363772629660137063023070813763595548146299478397675970560,4097),
    (1302,3835625244162525029723581646041252899839270298922651017326987895767037909663744,4101),
    (1303,445168096633133778045826987207472220607328048767437863204206458131554304,4105),
    (1304,3835653389499144118614980320523809951605519184111494762983408032149826280562688,4109),
    (1305,3835666406194557639000718701486863334625263458209467841800463357441339768602624,4113),
    (1306,445178058520098899488707229204272393861287542570906038997691749175861248,4117),
    (1307,3835696166529919229344683707528290683668253267379821142619333912256963171098624,4121),
    (1308,3835710301309481640639710425552194652907325753384611357212377063775457971404800,4125)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1309 (n : ℕ) (hl : 1309 ≤ n) (hu : n < 1321) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1309 12 [
    (1309,2504111448507368071765255292951994773048971380019814805001507242145300118831104,4129),
    (1310,3835737825482663436645540101555333379542046093418991746455665194594143895330816,4133),
    (1311,3835751463335070453358711442336698097610245026185135721259670136576741673910272,4137),
    (1312,2504157234704634993390417318941336660028712002100662444683767061322703496380416,4141),
    (1313,2272587025116519034056839403817772427121468421021601507489763287980693042905088,4145),
    (1314,3835793867671365122052879071262797873153003962143697318336516359728898773688320,4149),
    (1315,2504195511798269660906653901926254188408230255980266479929287133667930609270784,4153),
    (1316,3835822137232530370639250667357997348331620445472406025363625074416927079743488,4157),
    (1317,3835835775086711242435109215680525605143453956231082503380336569554738979782656,4161),
    (1318,445218528069626756507304901407471058433674716699390137749445699329622016,4165),
    (1319,3314801258095546081299514642937768345361930904397779557057006572847349214068736,4169),
    (1320,3314814274780849620169935988297693395566213984517452082382023484031129169920000,4173)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1321 (n : ℕ) (hl : 1321 ≤ n) (hu : n < 1333) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1321 12 [
    (1321,3199037314377973900437142905191176779491667395123405016974699031355121411923968,4177),
    (1322,3314842917028484991442361162862713319442404063348982880319535266117773208887296,4181),
    (1323,3835920956450499886145953662365135038590764948555947891682857590252937071575040,4185),
    (1324,3199076046988493214302105576229539453812775429521790805074230425433621031215104,4189),
    (1325,472849929426697549238107835587093349603723849307736659152169668449492992,4193),
    (1326,3314899704620809009902015458339233578998590756561857724408900849429247840444416,4197),
    (1327,693711548787249549391316804802274883091776926159737599031082744946016256,4201),
    (1328,3835992872659050708807448508588012633307056825266172226263731847174485889630208,4205),
    (1329,3314940990875910115901701046268489400335709952991342475598020704951895203364864,4209),
    (1330,3199159364882245888441763111083026494498549678002785667201816902913211840602112,4213),
    (1331,3314969136189294676081138372640851237558899017402387942990913840064513813954560,4217),
    (1332,3314984264820567977450684810588725251517055347548791309021851235923086756945920,4221)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1333 (n : ℕ) (hl : 1333 ≤ n) (hu : n < 1345) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1333 12 [
    (1333,14632608408729785884672778979789766697806074930794823785697903334682787263043357958144,4225),
    (1334,3315011913223025113721580795939327978228540442062720082388705749284605853089792,4229),
    (1335,3315027538778498481606472041398604340363777447468701086298960596289932514885632,4233),
    (1336,14632787828607644520687811876758029823954804695762107496876626550090718857659698659328,4237),
    (1337,1751862230943692031143314501213414639477065660544339058868811927966030651088896,4241),
    (1338,1751876489946500655281203197810810335265942462973305237552787741805468442509312,4245),
    (1339,583325027806218980567525848729393778025862037896414448890787343486222336,4249),
    (1340,1751904386818447785505216702547542887656888209981531557505671250765730108473344,4253),
    (1341,1751918273134137954144122587732129563732496595256527260932764887599602956197888,4257),
    (1342,638548437260152110554794770399291089199674437437047387357276304012861440,4261),
    (1343,1751945548842351600732866249577047321178542793069541440087143405278399484436480,4265),
    (1344,1751959932084960211339743911864735906873523141816144425610486194694625571250176,4269)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1345 (n : ℕ) (hl : 1345 ≤ n) (hu : n < 1357) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1345 12 [
    (1345,638558339906535699707361268793748739583186522892236593215577472090103808,4273),
    (1346,1751989319725989455495374703695688195610299699045188315641955704437898908082176,4277),
    (1347,1752002709122267975183197729719939023564686010454771209709146839623055052505088,4281),
    (1348,638568627607892867462777464477331022577981014214698844812633860165566464,4285),
    (1349,1752031848298802976255849384462030896030394667074892642853114270681921697587200,4289),
    (1350,2273110260420205205166656541494307329294676460707790522444179887280658827665408,4293),
    (1351,638578826448310650704093219276152308255823457797305677381077630775836672,4297),
    (1352,2273138529969930905422420378087123647600728797924276939885852940490479252054016,4301),
    (1353,1752088511653071240258072075727508392514597708073202598311840521871855070617600,4305),
    (1354,390125653278753134375068578995783335636381579465477013923084702308491264,4309),
    (1355,1752116035817413383745052740878375209094104516215546248802322250705167430311936,4313),
    (1356,1752129425210351529146204974981627202826630948638657281502754185777581259890688,4317)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1357 (n : ℕ) (hl : 1357 ≤ n) (hu : n < 1369) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1357 12 [
    (1357,390135733642067568163140853903015910587830573944756323964357081511354368,4321),
    (1358,2273223090196412872599207936926883991595351432179848528857130812661789158866944,4325),
    (1359,1752172947638305173212706191932872460214559308138196224421233002551350431408128,4329),
    (1360,390145962100383364493255051569285398199434694664496988497668588197052416,4333),
    (1361,1752200223350096147491349687295878228990858641455707956859355843714547649740800,4337),
    (1362,1752215724675435224142660378111475913865370407690163664094212458821502933991424,4341),
    (1363,390156338656540912223373343578658468252072155837925769574354908426436608,4345),
    (1364,2273307029238852536307316786991909835687890208407849291177408608951970090622976,4349),
    (1365,2273321288257063081481455223634043672391576328368235247538788662725100037898240,4353),
    (1366,900895642057528194179279924540279996229530197439841650432485892079304704,4357),
    (1367,831881367617038050503460277464780356670531325701328401838928190705377280,4361),
    (1368,417779821928297190502204820709211260131912317129343509305682973692813312,4365)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1369 (n : ℕ) (hl : 1369 ≤ n) (hu : n < 1381) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1369 12 [
    (1369,900906222653488140134312887878741171946913967045750624592191215995650048,4369),
    (1370,417786591535419910772706023395855165582330735137359629910089236839571456,4373),
    (1371,168720125104851568920655151317662355560563448865719776331881725952,4377),
    (1372,652452845443345941566518803234306721712837808763503920726981281862803456,4381),
    (1373,417796879232329751763773066542615422618364570148083540289380805140611072,4385),
    (1374,417800367703337711331849489980106798089899613151458207522171855196782592,4389),
    (1375,652462866566114151296103085354775233116130812587591191050607997945159680,4393),
    (1376,1752413238893123795712229256311825645304618037283786791815913756606475883413504,4397),
    (1377,417810122256827475296945990890027209579959372643310884386532686367350784,4401),
    (1378,900936700696531800758718976255070152518902329713529868093883580448137216,4405),
    (1379,417817039959205780371902819476887576389345921286982493196999429304950784,4409),
    (1380,417820232239618613350996068270665835813620789746374216873572555421409280,4413)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1381 (n : ℕ) (hl : 1381 ≤ n) (hu : n < 1393) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1381 12 [
    (1381,900946751440404838682313330223653023829805023486197129914277276286017536,4417),
    (1382,1752497426404934977987678339708729001250494833264516682187350411247898948182016,4421),
    (1383,417830638412398353415237298208493867412793306569142159522753462592184320,4425),
    (1384,652494348365753759726185059696555181449892594571440702749122711317995520,4429),
    (1385,1752539209584058435545228208756720090610765164851422093746879104436926641848320,4433),
    (1386,2273617870158248788392854682741168752802500756424499358902743596515936424755200,4437),
    (1387,3778930780366578439973444787638124708120494179641418957715299704339146658545664,4441),
    (1388,2273647257800755695584466119647916704609480467460714206663777959431809676763136,4445),
    (1389,417850917614037156231105932679583537047824187246556679846939295738150912,4449),
    (1390,1463127314065971673433234258526527543722023502871016833765064107354429567442944,4453),
    (1391,417857361411462317735102636853311608998986326375098181029404680476909568,4457),
    (1392,2273703175764822365939358985629624992370653266096950393051373469065183911854080,4461)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1393 (n : ℕ) (hl : 1393 ≤ n) (hu : n < 1405) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1393 12 [
    (1393,1463169842635504058393587881287473666804294747937876838373162545110384687095808,4465),
    (1394,417867560251527798574360821243493824610767821683222043031997547300315136,4469),
    (1395,1752681178543481852905457968163385329959023225749272362900852626772174673403904,4473),
    (1396,1463211004664433245527940400532661646532506532856402135273023416539498376994816,4477),
    (1397,417877729471546143500499177801005601721703563744239185817815148225241088,4481),
    (1398,417880951371083378198906368692581537779416199853387620651619206574522368,4485),
    (1399,1463256915081971306274146704705389998866565641634349398943257645195214117216256,4489),
    (1400,1636960605376168753953400481131275189401953040838020902326330299075254031286272,4493),
    (1401,1636974367458591587552451213523201370271610955156763923283330768212819546955776,4497),
    (1402,901017521315227918393533051107126543963414067343526465587207725648158720,4501),
    (1403,1752794256779217626106679571762518102724603035596250392822873856980722737446912,4505),
    (1404,1637017020255322685739353935664054836289632577661514399097270130448615766114304,4509)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1405 (n : ℕ) (hl : 1405 ≤ n) (hu : n < 1417) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1405 12 [
    (1405,901027927487711850013800612711112332798909035280059326075034150659612672,4513),
    (1406,1637044420205857235084581330366539993771787659993861691930079380619291187666944,4517),
    (1407,1637059921526200558229371424284012151252417632986444833280083011971480671150080,4521),
    (1408,1463380497789676470522963215317126432107785305974004757930289631988268127019008,4525),
    (1409,1637087569930875834298295631942230767983482169713323759407449616187908026294272,4529),
    (1410,1637101083555248221506676107101832729076336382348658162150273433265558778019840,4533),
    (1411,901048088214376026238380891550748522568990632803296542783736844932022272,4537),
    (1412,1637129228880013094834281588978050095715562290893288053494044635962125945331712,4541),
    (1413,1637144357511641825174085841163693297991843800917704442266714836184230758514688,4545),
    (1414,1463466797236165961174238676170627633826126205141151381775329849837638569222144,4549),
    (1415,1752964495288189027137069440113019258446053681132997321462232314649936103727104,4553),
    (1416,1752979251222056181433328747272475808995191716938394013968538378290221266567168,4557)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1417 (n : ℕ) (hl : 1417 ≤ n) (hu : n < 1429) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1417 12 [
    (1417,2795121720193173689000086596748914399541175127090949200923151160055565850320896,4561),
    (1418,1753005781546748984872014764365688537501217060257164818792371234354273641152512,4565),
    (1419,1753020164784361842931199258081998067365334865067601681022661117525118543273984,4569),
    (1420,1463554863543081726491071298980111869496356144754923712177659463314170842333184,4573),
    (1421,3316242881357549784491753570582851259696587555457247152642768660831346988187648,4577),
    (1422,3316255525363182425528158104514664731353279823322448026403758014343498887659520,4581),
    (1423,1463593886030702648108229862124364482123668506699171508096887897379783171293184,4585),
    (1424,1753090590219160611045590310990045264895266027732118329458713667473852401991680,4589),
    (1425,1753104973462124649072281503043770190879418489710735754542913356121065558212608,4593),
    (1426,3779482036809639872586978648196986062739359121763519852483052344695323601346560,4597),
    (1427,1753134361103213132174259682268645039519617746222914752118658844876290017271808,4601),
    (1428,1753147750492870140691706041280093138853399290801822791825020637079512057176064,4605)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1429 (n : ℕ) (hl : 1429 ≤ n) (hu : n < 1441) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1429 12 [
    (1429,2795290095240622959989807831685055126272545053079825233539863685610096976166912,4609),
    (1430,1753177138131858959548560940985756191977549837677782193254211343167826177269760,4613),
    (1431,1753189533670190126438449855218494170101797465092050828127018429702345827893248,4617),
    (1432,2795332996504724644296918148520247293286972095332866397669140714342969265545216,4621),
    (1433,3837477024508677476946772856672233912521842840453011372080476233877359018852352,4625),
    (1434,3837489544288286294772810627661718147887961435688783092435271347129629569998848,4629),
    (1435,2795374903918385765672661681952993866691120279631309851367706335329392828424192,4633),
    (1436,3837518931920623982207362194261381734344418146003896482648372411643707515559936,4637),
    (1437,3837533315163824974884857040226404551342181026544741718347474330169555988963328,4641),
    (1438,3837546608319899729602832824745426871322226268906156739221268961072840618475520,4645),
    (1439,3837561833191258319656469873566360418417937249634790248736186869317168783466496,4649),
    (1440,3837575346818971080672107924750598223859803969918823760759360516022720999186432,4653)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1441 (n : ℕ) (hl : 1441 ≤ n) (hu : n < 1453) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1441 12 [
    (1441,3837588391500589708274174248820956145523127558577958806301799324317338191724544,4657),
    (1442,1753344892015989413402562831642793127946501230819241647673710318682830096457728,4661),
    (1443,1753359896414202713658778641365930172733340393334391760358069992222145405747200,4665),
    (1444,2795502365398533624885991733350932621551795239647634023511297023948143984730112,4669),
    (1445,1753387669051552943232848424069659762116727405091908576810115036955554540847104,4673),
    (1446,1753402921916123197575572684786472432330156398102925186157815750443803632803840,4677),
    (1447,2795545018201214867538044610473611668959341908031571313541818539548028403826688,4681),
    (1448,1753431191473388599290062572073205184581246886571117142438792024242209189519360,4685),
    (1449,2274509355124353022685093304775759246040424015062031130111197293875540829962240,4689),
    (1450,2795588167927622273888082495515436375836069776994457680979065703974714764361728,4693),
    (1451,2795601777792316898391215438636756691567425700002395158378266375468212269604864,4697),
    (1452,2795616409504800551835216646478709223701166772110913303008257964614391096369152,4701)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1453 (n : ℕ) (hl : 1453 ≤ n) (hu : n < 1465) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1453 12 [
    (1453,2795630323807729207343405464173854794043807282603311620801171862320827204870144,4705),
    (1454,2274579656332891012099535754319731424035829698473221780998315388547961993936896,4709),
    (1455,1753529886467045612216079234813938756829317397312717695880315007985709561741312,4713),
    (1456,2795671858527413413615671804275425623548408473778903106129449664107904493658112,4717),
    (1457,3316751733421434569771711524376065157790920749027985219035737093982291992436736,4721),
    (1458,3316764377429196493282370070336719790502708130065244569118437392675186550358016,4725),
    (1459,1753586080891803141510661345572878269061366105688511434526970199318181175705600,4729),
    (1460,3316792522759164451561996775667659635247066671830052210022892087340277095555072,4733),
    (1461,3316807775615220865790431110538564045637620156229465068908932401837232815652864,4737),
    (1462,3837886836886857880785172780131008211221973344739532853053478452735681670004736,4741),
    (1463,3316836790565524709338579436168486886915229347816035928687865671514604702031872,4745),
    (1464,3316850925345057502693222549735635878994842081238647284559879630745723078623232,4749)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1465 (n : ℕ) (hl : 1465 ≤ n) (hu : n < 1477) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1465 12 [
    (1465,3374760456112005769439822282683812857725918867855735234016152510675432889475072,4753),
    (1466,3316878076817048489156438669805161827851193935481235138291990810459644182478848,4757),
    (1467,2795827561569515340680805647716389557699531343317185504369350559728295830519808,4761),
    (1468,3374802984678197778698802899287320536730377327165706974654125360520228963106816,4765),
    (1469,2795855831129321399324263131628160726641036192987812848758572626408141958692864,4769),
    (1470,2795869468983650366516156905681104371060056635116916354724048410590855892631552,4773),
    (1471,3374844022480362667346059500144434008025543748186786387477900092947741807558656,4777),
    (1472,3316963133961020152803976155562485355421841452789316749064510268367403131928576,4781),
    (1473,1753783691341003917474071656126133139359028419071306481759896069240510076731392,4785),
    (1474,3374886923744227396959995658634305886890364418097104707189795736299548173180928,4789),
    (1475,1753812085130470366802921596061967006230612321770798835665408848506180300054528,4793),
    (1476,1753827337995307193750956646618760684093647627075640882979319064915340943613952,4797)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1477 (n : ℕ) (hl : 1477 ≤ n) (hu : n < 1489) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1477 12 [
    (1477,3374930694622573309136776506960801006968966835992026447672513359106938100645888,4801),
    (1478,1753854613708486973058386597233592269627899192601457800142798158680733019332608,4805),
    (1479,1753867878861802845523913598994397093832707029449594047149704382240518660759552,4809),
    (1480,3838139896380487623369497043156822304224109985519851248997755633608180586512384,4813),
    (1481,2796024951560380373430475835001915114256866648209708812724244239189307019034624,4817),
    (1482,1753910655897395995225576687338878356269007629970202644710148442532003548250112,4821),
    (1483,3838182424949931151332485283810573150983754673153845394967063421100687853731840,4825),
    (1484,1753938676991585576403338357288265329599443178106809520855229475785336136187904,4829),
    (1485,1753953432933018761062957124525995141759537862839909724269307182498934919503872,4833),
    (1486,3838224705058428143629282729295122546932812258196736616009402401502077173964800,4837),
    (1487,1753981205566880520947259232437688009644338699744579895300922184340785178058752,4841),
    (1488,3838253816228449210272677452109016885505515878828528680757410291815288515502080,4845)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1489 (n : ℕ) (hl : 1489 ≤ n) (hu : n < 1501) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1489 12 [
    (1489,3838267854788146305028601404301807376075672852187218279682388875879065454714880,4849),
    (1490,1754023609900812245421168387197216971534440291412969504025425804610824888475648,4853),
    (1491,1754037993154416119185869211969360694625301806756949989942957484469141552078848,4857),
    (1492,3838311128747850663463606514099039761510539066924097267823352906762589916102656,4861),
    (1493,1754066386945478710096997771445778924917816544082934139409445373535436099100672,4865),
    (1494,1754080645955441984705208912317349759602340899542963061912951118232746662715392,4869),
    (1495,611456916164725250567306455101368212746596161724112880134338662062088192,4873),
    (1496,1754109288207747299874474843959321376801995792218442693949400597200738346901504,4877),
    (1497,1754123671452100145058674798738009650020272226541024683163501068321372523683840,4881),
    (1498,611466759574960510565532549727981253423452068604543711087760005640151040,4885),
    (1499,1754151568314115009394148106897161595383930900359247944143557330614110614798336,4889),
    (1500,1754165081933698978756581865810831286937163048770031455697732785631142184140800,4893)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1501 (n : ℕ) (hl : 1501 ≤ n) (hu : n < 1513) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1501 12 [
    (1501,611476869556912870599379927214534268921099084862441766000207068244926464,4897),
    (1502,1754194221119988531669687593216178319484794864720212591006326783742242724069376,4901),
    (1503,1754208107433875226975591143484953253765174493028287569820376195877211059183616,4905),
    (1504,611487186872531256477581840157468498460189800286018268998560359324475392,4909),
    (1505,1754237122384001358857813943909175407828312151429678667391792079404010890969088,4913),
    (1506,1754250263310552930681629353760173972834420696750927291246411077486487437869056,4917),
    (1507,2796394223077179363224024417016043732373547708006048472575111267032383308857344,4921),
    (1508,1754279650950015654385702922795137605116467343342511119640261854719251044851712,4925),
    (1509,1754292294956122200713430653296512563172312955062529083785173797855631111544832,4929),
    (1510,3375396893884517334390327716255579048873603983984069547698548929517746397806592,4933),
    (1511,1754320688742159418650749439038073308591575249465628514411591844855825006477312,4937),
    (1512,1754334947756733398364812494223377717466161846145783399069500138295946771660800,4941)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1513 (n : ℕ) (hl : 1513 ≤ n) (hu : n < 1525) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1513 12 [
    (1513,3838606219885483154261335947617334970646787243205354034303344924559164076957696,4945),
    (1514,1754364086936490298572964047281371147210387235823422712117321800674007029866496,4949),
    (1515,1754378345946157386099656008957941635160643111213902341678947296869557077909504,4953),
    (1516,3838650115002536437916353003358193545055034724380072603761336560960727197605888,4957),
    (1517,1754406863960377327133918625935400393119695355894183332198655868246864909680640,4961),
    (1518,2796548559565316591922915445831497464909919924093133711035133660496377410461696,4965),
    (1519,3838692519343619527325102752555761491588921956492701095444576765487006249132032,4969),
    (1520,2796576704891973796252538918591931165031838295347918929116838139206114590228480,4973),
    (1521,1754462533463142033440056249632587641732783275328573132924490429875029413609472,4977),
    (1522,3838733805597094873962191929196244989996964160753558670702644576675617795964928,4981),
    (1523,1754491299950310821536597115038533883192187408991458159328474019031665971937280,4985),
    (1524,1754503943948199717703329023003249024736038591399630987587884217760846732255232,4989)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1525 (n : ℕ) (hl : 1525 ≤ n) (hu : n < 1537) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1525 12 [
    (1525,3838777576484073103018432767462368318647547229407369819256497186384604004466688,4993),
    (1526,1754532958896463137228521908126476158941396070609785213599194138504580584734720,4997),
    (1527,1754546845208635218780246122094102838476725772440159594890086749690476358598656,5001),
    (1528,2796690183836803117664286378745015119844541648277466451555805356143914909474816,5005),
    (1529,1754575239004545463955565670863616888406271110107988539874775697283542927761408,5009),
    (1530,1754590367632096634072945269851672422557410858408655590594459856677353775308800,5013),
    (1531,3838861391312372777873253236435083686545290471272079323726235467946927869173760,5017),
    (1532,2507262841672990163614657648147795172044052009487778136517312980734106116087808,5021),
    (1533,722013753463887073313751854470080636435711055169786595822017716937457664,5025),
    (1534,2796774247128915796954669275700503388357341196855446409007481186619676483837952,5029),
    (1535,1465175669869926654911285777673255627808284879351310947130421159484622981660672,5033),
    (1536,1465190053107776465253236648730311458871021738733363742791544047429764373757952,5037)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1537 (n : ℕ) (hl : 1537 ≤ n) (hu : n < 1549) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1537 12 [
    (1537,2796816651470235838209142342260821031435676145088115518851454398151758682447872,5041),
    (1538,722030514578079329933769644306925934327644160141405904045016920680357888,5045),
    (1539,597802687282289996573846038474852259718974854546879766079452426070294528,5049),
    (1540,1754731122295897912095592191772800833750576614572397845707669254433427446906880,5053),
    (1541,1465265737669832636295410867007084514610133393507572893883476024989108268384256,5057),
    (1542,1465279251297841589407187757093597333624211269036876060930379667050536845049856,5061),
    (1543,1754772781243794461321271248722658053264972017093806894219511465533711319941120,5065),
    (1544,2507433176796981559165061819687890814309260394616554249980795550743558846472192,5069),
    (1545,1465321531400839305092868227511705657129552500559820870119645026836840159731712,5073),
    (1546,3375904130932957749420748772788893960239516736687383833849817280289968608264192,5077),
    (1547,722061081476381598322019036976738849467319376158660171159052139262468096,5081),
    (1548,1465362941894292354869291552152590650400645448652266871165793436326050479038464,5085)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1549 (n : ℕ) (hl : 1549 ≤ n) (hu : n < 1561) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1549 12 [
    (1549,3375947901813729134497428762614799472147116368689773482226256213304784244637696,5089),
    (1550,1465388436946952777226569131538780402258644127583549609397985488866163171024896,5093),
    (1551,1465401826338354021357059774411129752376788373801491519985770920633482667909120,5097),
    (1552,3375990803079101147949303221701548881171015692780234798879896777480768890019840,5101),
    (1553,1465430717043092030382624882160454653546879834685333723389245689283276007571456,5105),
    (1554,1465444230676244830691155407243883668015450410088349814502130695329754351648768,5109),
    (1555,3376031343943704468254951833913588742774123823876923976753174066039971909861376,5113),
    (1556,1986542285167809266163343155750815786992693104853174349579852286247677433397248,5117),
    (1557,1465491148757872199930089125528605787115006131555058688952719570603400472363008,5121),
    (1558,487437673072757877478648437930313064606900989718148896520972621543333888,5125),
    (1559,1986583695652304188255623312162750034337027326748584780228754546368372879908864,5129),
    (1560,901549058977670837890847173863496122690406542080737666937271702709051392,5133)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1561 (n : ℕ) (hl : 1561 ≤ n) (hu : n < 1573) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1561 12 [
    (1561,487447931151297353749203297931864391159964060284851468826591586637611008,5137),
    (1562,1986625851529248463277028303932725063502718105203115252123716553292790035480576,5141),
    (1563,1465572313313356569482615526974299952131163225666225908148630511532640458571776,5145),
    (1564,3202467344938638183390458518746804745153267031913577913605021756834457313320960,5149),
    (1565,1986667634718511522679500827379459710848441041555388423961833833072937436839936,5153),
    (1566,1986681893722916283404664402226824662484188884691853286757706950039049685532672,5157),
    (1567,487468091876340468289363630865270218993041636325180534897280191350587392,5161),
    (1568,1986710660205474368105079309085150897309909245063698663428240890817958336176128,5165),
    (1569,1986724422295996376784573291874607815416726052933722491984647723297226933878784,5169),
    (1570,735941248058570569044735085426019033749035030421828069206365457640144896,5173),
    (1571,1986752567627827046991247836583188892591580376258382769621358223250302312595456,5177),
    (1572,1986766950865084475213149041933723794037227008510066603248132891420584705990656,5181)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1573 (n : ℕ) (hl : 1573 ≤ n) (hu : n < 1585) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1573 12 [
    (1573,2160465382129464875841343864892549199370191764520656689469435259442167864901632,5185),
    (1574,1986794971962318243162942763007319136427811213387177280276157690578622193844224,5189),
    (1575,1986810224821744649871869407418495489275417201579476790924539824832045646151680,5193),
    (1576,1639444378748984794639906538036948017607664943849311554600118552059868835192832,5197),
    (1577,2913175236026739518097847646350797685201350259683476865923683688080955205394432,5201),
    (1578,2913189867735645845184263296059182656716055727795228716556300489869988492091392,5205),
    (1579,3202679366635691170818312961178857576421381361212106734899399676722634955964416,5209),
    (1580,2913216646514811766435509945508650068940916908738411560479216071806330430013440,5213),
    (1581,2913230532830205745473425600390434771647913532701549473186918702364612549394432,5217),
    (1582,3202721770973315408005326330003131263763897952088807369740483192195462694707200,5221),
    (1583,1986922184976257241951749995101905347650611462001952080362883017658850567954432,5225),
    (1584,2913272937170077736987246464864934637100981537365088630431328538823844742438912,5229)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1585 (n : ℕ) (hl : 1585 ≤ n) (hu : n < 1597) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1585 12 [
    (1585,1639570597911894142713277220756193792966582396964844894700350022765449793282048,5233),
    (1586,1350108871645829052051145044070350520794462992300220749211114336571154842124288,5237),
    (1587,2913316956518180216842918292285964832558524477806651523315888478582678688653312,5241),
    (1588,3202807200806357094647433917561398562005272674477349544539855151784507603959808,5245),
    (1589,528952782271553178534098838578028098018466513711409517776087511884406784,5249),
    (1590,528955974550323764027685371530903307707448718258122018181810249463128064,5253),
    (1591,1639656027749872342632675641359222453847195322529714740858998267167953779998720,5257),
    (1592,528962625681429073806401518940586249630560371661012847304438406017835008,5261),
    (1593,2913401144030317212723421693353723803383488853479981549375486187694744342151168,5265),
    (1594,3202891388325352550625970458007228697202126004336654862108058578108513920458752,5269),
    (1595,2681841163065136869002063900110329669242170353481379723908931598375597380083712,5273),
    (1596,2913444293753650815235130512321833602814382687438345286149886424856387456811008,5277)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1597 (n : ℕ) (hl : 1597 ≤ n) (hu : n < 1609) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1597 12 [
    (1597,3202933916903132206952582251128312584430839047236897937618409551378907773919232,5281),
    (1598,2681883194712154183523721727871615030283903950286233967213202590484035961487360,5285),
    (1599,2681898447579827860730312959663455269054794017122402857772248225306193187708928,5289),
    (1600,3202977563555335819492004948075027368785351911549761146329708604992792420007936,5293),
    (1601,2681925723283164232515761342479466711635417277728071982146454448017214959362048,5297),
    (1602,2681940851912959871638672804663160742191226498562822074734511123753688151203840,5301),
    (1603,3203018974035071941248740411206342938654470878334969972406214877381924009697280,5305),
    (1604,3724097054986709284403634045770018141217337816401911477542993939188769928355840,5309),
    (1605,2681982138169390545327735821796699309983991167327937414466177596221952770088960,5313),
    (1606,3203061875299055148036643469655937325943887805640891085411885291277732882317312,5317),
    (1607,3724140080485289394393122180894880796679213314692630119268961008700788019355648,5321),
    (1608,1639897354376740370153213417966774582503075453450768273324601350112811923562496,5325)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1609 (n : ℕ) (hl : 1609 ≤ n) (hu : n < 1621) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1609 12 [
    (1609,3203104155412281320938842344822862285334620732910237081293454021016456796323840,5329),
    (1610,2682053184760060573553929854805442986568658568562623897925130055902390865166336,5333),
    (1611,2682067319541307982255566861609844231384354805622454940601972322053591336501248,5337),
    (1612,529031203685111901927331376862536715209193821125666851248001778721693696,5341),
    (1613,1639966910191647536812090626881949105568107735062950152376096142887362136621056,5345),
    (1614,2682110593499682772599460465332667568833112638089236146605280421609976185028608,5349),
    (1615,529041343284271793566690798360117922815688148616530405697190419126788096,5353),
    (1616,3724266299652809444678600819922048044635329062638839001121175792889244557524992,5357),
    (1617,2682152500916921223779703600141671854901754196318307584366102493836036781965312,5361),
    (1618,404818857298601192134151378099811492354194823731502737961266009672228864,5365),
    (1619,3724308703988807923355919082571483569310347180712190400906482746782488567013376,5369),
    (1620,708503460143661919545234893782247220917561481502916984319618350884454400,5373)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1621 (n : ℕ) (hl : 1621 ≤ n) (hu : n < 1633) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1621 12 [
    (1621,653292849395856467166563438510493489266682044482188213023266709768519680,5377),
    (1622,3724351729482481139502450580203400375536139703295521170990539757656132905771008,5381),
    (1623,3724365367338376626307124350035385128809134251905620610310012128590440781873152,5385),
    (1624,1582230806892258849448546140920553906371379678047014837211237363770698435354624,5389),
    (1625,3724394009592189222885874862613939737798274471367342502734069246566412218851328,5393),
    (1626,3145450873110306977045554451664490501439580520558458119933989322088366140366848,5397),
    (1627,653313010123683477176611025002774913090130448040494299493226487349149696,5401),
    (1628,3666545283478322641949482966027031138493606866140344306388227654636595996786688,5405),
    (1629,832765402047608963965388336175621231487677964031382943861694302343643136,5409),
    (1630,529091952436490414264699103528731147754217513797641615191110270618943488,5413),
    (1631,832771905083621108779060893054268884686052676087472019195525298032689152,5417),
    (1632,3145536799869144871152867859473144336382934802696162266474145717436568086355968,5421)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1633 (n : ℕ) (hl : 1633 ≤ n) (hu : n < 1645) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1633 12 [
    (1633,529101706988669047579847646147896407127197609334810135346672079444500480,5425),
    (1634,460087830814943590244138375491926354902438463000862114153483125765455872,5429),
    (1635,3666643233084381259939442887792258835284113044312502745487647804980959855665152,5433),
    (1636,529110981054799826324483553559156114045633767413520214963828783619268608,5437),
    (1637,460097674225531152155415353598667305618285880483984560925055694754930688,5441),
    (1638,3666686631278889853141583076581636728432342904074141501972773271582258120843264,5445),
    (1639,529121986191618980205522492185347371298660878474057836398996046347304960,5449),
    (1640,832802323887302563449734171856755864210318757259609963764669653124325376,5453),
    (1641,832805456929170783369354718355216013129497085473187455577220310117326848,5457),
    (1642,1582484487541819090372292556702585183091587901742522771907568588992696134213632,5461),
    (1643,3666756559787981269394617651031899876963241946520196625230877705169479930920960,5465),
    (1644,3666769824952647836807428057078839530207952205840600159580605086355120664264704,5469)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1645 (n : ℕ) (hl : 1645 ≤ n) (hu : n < 1657) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1645 12 [
    (1645,1582523413407887243772548488364389956633621081259037334804971719439452192522240,5473),
    (1646,1350953825161745956737553925124292744995489588389471302479503208408000269770752,5477),
    (1647,1582555368409078339942539643619767691147895956309763868271374384148189509689344,5481),
    (1648,1582565817742793106986762169461842967325916782830302355934695063960459818377216,5485),
    (1649,1582583513727310560494572813948612490257001039851177055327370326366584775606272,5489),
    (1650,2103662298536719814905476794488956965078393254041635044691601555398029824786432,5493),
    (1651,1582609091705748984125775111707741570411662089384500236065849555841288392957952,5497),
    (1652,1582625545372968687074927005487641679409139117179908223589727254353304503795712,5501),
    (1653,1582640798242416217792576161053667627004990376708952805458740457008696128208896,5505),
    (1654,777635493444645465557709567924466903822754691950170312174946594732351488,5509),
    (1655,3666925431752801769717423583706387653200843294162252042806150898872298217553920,5513),
    (1656,1582683451009416337241515734839167313312565190437464705264834869935330818523136,5517)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1657 (n : ℕ) (hl : 1657 ≤ n) (hu : n < 1669) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1657 12 [
    (1657,777645721902982447116282615784435534874949776800373213181489508191952896,5521),
    (1658,832862835685954203974285166403650994279978989918064416494793523003891712,5525),
    (1659,1582724613036630909611859809815398276408465880910915092876895214160286988034048,5529),
    (1660,2566968552054928091306203578299527240642929724587274995480043051309327201484800,5533),
    (1661,1582752509909515975100818093193843521202431664477995864010201032860951908458496,5537),
    (1662,1582767390078039269162849550812010099765597124601068924224901795433140696653824,5541),
    (1663,2567010707926965470314343441298934182050220823175704597997125767105370115850240,5545),
    (1664,1582795908099325007266063719373575208199298242984406035492945149513396481228800,5549),
    (1665,1582808800568181563762880847556303542345288500429089576467921402072133189844992,5553),
    (1666,832889097911752439756194564121613956870012005394111968971860055426170880,5557),
    (1667,1582837691283207267181953793250737997537811771965019131457523628446928230416384,5561),
    (1668,1582852074531137438378498510736451837341824619314388662249749598403582606811136,5565)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1669 (n : ℕ) (hl : 1669 ≤ n) (hu : n < 1681) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1669 12 [
    (1669,2567095268141445125008320339058904255851375492122934647770807397048839720673280,5569),
    (1670,1582879474469070714683723175086320113496549974298130013494933400570820248477696,5573),
    (1671,1582895100024366368830460850130200176718475224293798490704816406413383521427456,5577),
    (1672,3088202819439619308134508794046869122566066009138469922572791745482752136732672,5581),
    (1673,1582923618045622489437395745236449239840797252713022110565391071194733731487744,5585),
    (1674,1582936013588742075836663444842788338011704761785388738908839880787475416367104,5589),
    (1675,3088243981468015352762885718611931282327701956079235869780647835688431643648000,5593),
    (1676,1582965276998307458595373522012860698221611032336615822304777734199406227365888,5597),
    (1677,1582979660242630682568820215965554910527970581371146280902903282184973644283904,5601),
    (1678,3088287752345327886287910025679814211392660942887221815169375677124848348495872,5605),
    (1679,1583007557113396341423009803809847838509845205029829890327352858488518201868288,5609),
    (1680,1583022188815651540230381319315097527467615559782555911731852677087523265282048,5613)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1681 (n : ℕ) (hl : 1681 ≤ n) (hu : n < 1693) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1681 12 [
    (1681,3088329783992315581642795287350966706101170783628622825969587410011137318854656,5617),
    (1682,1583049340283828245839781712592734273014633549411114218414404787384760962457600,5621),
    (1683,1583064593148576214385950077831701086329969654303472073176191301918817878433792,5625),
    (1684,3088372312565099483765343050753075953917950904275237037285165018707187467247616,5629),
    (1685,1583092614246843359493549742334274987334876165419828453659127176861354065281024,5633),
    (1686,1583106749021706209357008729543246877820252575370306694295502903624886718267392,5637),
    (1687,3088414965367632631274798610256810988665239199149197530652845296864335936503808,5641),
    (1688,1583134273192966056103443078470907652622352756391241606350155088323709181689856,5645),
    (1689,1583148780665560863809563496035917613487843667715835004464650831470550896787456,5649),
    (1690,3088457121242714194763828248602317910845158021725007754079488324677234361671680,5653),
    (1691,3667434159574780324541274597263065467669550285720352034880368617543204426735616,5657),
    (1692,1583192303094932935123080564668210752262427404055439359558838359158138180247552,5661)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1693 (n : ℕ) (hl : 1693 ≤ n) (hu : n < 1705) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1693 12 [
    (1693,2567434378627624378502562377021415582622666417903029698223487728078452241309696,5665),
    (1694,1583219951495556977667811877543754285664615883027799592146171878369255475085312,5669),
    (1695,1583233962039341013186226818217182743215634254008376402381584320624377962430464,5673),
    (1696,2567476658735825180972393250844121415776316045370407053139589940453141874294784,5677),
    (1697,3146454318223377527284927503492899839975121026105352339776136955179083622170624,5681),
    (1698,1583275496762365594759700397934155212416556007906205343039389031206101873319936,5685),
    (1699,833000337338182667463072472665564374697427738262016584461046055818674176,5689),
    (1700,1583303766326960075372375662277695425445846803065683887149531988610663963582464,5693),
    (1701,833006830528928733479695368452111463521127662677964575676231324170141696,5697),
    (1702,3088626862831033235138155156576373056446757187048193218702299970684440382611456,5701),
    (1703,1583346791816967104588362436043177875869632758150309198505597186083420092350464,5705),
    (1704,833017885032167490358123281951366645826734436697964641269112522364403712,5709)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1705 (n : ℕ) (hl : 1705 ≤ n) (hu : n < 1717) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1705 12 [
    (1705,2567604617143276529029027983922010336531547383409456476284198629339593957523456,5713),
    (1706,2741307107035103656926922168382851425829656660137288272136033443816962829402112,5717),
    (1707,460333662668023319377111510035768348002567978940238260567250744734072832,5721),
    (1708,2567646897249970048408680309794047245482097885493215104880577404901509095342080,5725),
    (1709,460340491513500770482105691444497768992394774055801508664287305690824704,5729),
    (1710,460344009603393032838199695528195692172482094896612741588294311928184832,5733),
    (1711,2567689053125110848574884770848208809764303709903375972680181011551823258419200,5737),
    (1712,460350571876378160755988590030952861171339821802855206980845451638595584,5741),
    (1713,460353941871776721997878468935302159313589156095151599131086601788792832,5745),
    (1714,2046668049746611955170394074251989433990039293994909293328163017388036226179072,5749),
    (1715,460360652240164946812568841306885067987351164691814633990749670567854080,5753),
    (1716,165706556874483248566834975577245970419191198694023247605206654976,5757)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1717 (n : ℕ) (hl : 1717 ≤ n) (hu : n < 1729) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1717 12 [
    (1717,2046709087538963052192070937811503326566701329851952219852774129389011300933632,5761),
    (1718,1583559558909069344091027188376226769929673955173981298053315972391712458424320,5765),
    (1719,515587260344875427234782384355806785645278594870287563189169340938297344,5769),
    (1720,2046751740341466580606155780321443839738069176719667987830073977092379226775552,5773),
    (1721,515593970713291899193792950089728805045806973109767504560520400787324928,5777),
    (1722,515597192612822072335891690417040486437271259227730428909717775312191488,5781),
    (1723,2046794393141959302379792170905274654932897717219122891490303139170495847276544,5785),
    (1724,515604080696075975782264958708668872030897650308555153596872903835328512,5789),
    (1725,515607480309696605305215322089030189116156595105869918510989490061131776,5793),
    (1726,2046837170176193264499515571853007917001189293210372245558286134161348263264256,5797),
    (1727,2741602819329848119104390592846249729480998230204567626539184421277827370541056,5801),
    (1728,515617708768378827467652934501030363709883849735516502611725000938774528,5805)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1729 (n : ℕ) (hl : 1729 ≤ n) (hu : n < 1741) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1729 12 [
    (1729,2046879326049412115913200669280561385443799442888965233944239912773054385283072,5809),
    (1730,515624182183709063779696614956712010239427094449135747518943250026029056,5813),
    (1731,515627789130551613162468669354456623086585068721017714916991955051782144,5817),
    (1732,2046922103081783366436993258345857346873656287916143254407608613780784908115968,5821),
    (1733,515634558737935617789338068902749644607111282761758595451755474662612992,5825),
    (1734,515638076828229615046355254827750790153178609911498605634479318351601664,5829),
    (1735,2046963762032931433986130680311143556717363051037350482128391276764928705863680,5833),
    (1736,515644402148220309967097631004292147383771630020541632244918152562294784,5837),
    (1737,515648038715610594465735735449040436613818333319835690237964560846405632,5841),
    (1738,3089135093739964955464907349215603548443608643152091044151326696132596115636224,5845),
    (1739,515654630608107735748408512036495683249454278214089405784901793756897280,5849),
    (1740,515657970983134320050872750205779904557797616727665206833362719446597632,5853)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1741 (n : ℕ) (hl : 1741 ≤ n) (hu : n < 1753) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1741 12 [
    (1741,2047048943406474631087088855019211825835758486622717720330242149605241749135360,5857),
    (1742,515664977542025869213004464807913694505372957797162979225725285651939328,5861),
    (1743,515667962489245028725501380213613535882886319393053510999148561867399168,5865),
    (1744,2626055907551313552989680421465573047227247542348960515028011299441853967458304,5869),
    (1745,515675057907257173128347837292967812651007462588568059783545505258250240,5873),
    (1746,515678309422317322838820471810990987448612300407819193625831314703826944,5877),
    (1747,833162097055131029459883264666383449368201473202015815390337898459979776,5881),
    (1748,3436652032719450833963529005037754220456926596662826102735733474353418616152064,5885),
    (1749,391456777828951788001231886376594992006147523355923427510848749814226944,5889),
    (1750,833171970084554246822392213446623905489564935725216119500182468487348224,5893),
    (1751,1584024764333736850469430930504253411398126169340753407993364368671098347495424,5897),
    (1752,888392684019609866581526978446218921572758117008200374026402087586652160,5901)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1753 (n : ℕ) (hl : 1753 ≤ n) (hu : n < 1765) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1753 12 [
    (1753,336256461574301753005551980853087065723795123758376613009944224975421440,5905),
    (1754,1873545127463619730294051389896219406708397885393916121611695685926915339542528,5909),
    (1755,1873557771469667038034795832609458057075243787831899181750454222268139884675072,5913),
    (1756,336266541938074415284099112140668314334487586939963105067197682091499520,5917),
    (1757,1873587283338967864604909534736361914688754768928316532760756854258035530776576,5921),
    (1758,1352536146934352362245816839306926970013827468865637301066780549974707786842112,5925),
    (1759,460508204639036217688961980479936698951572870505764674485796917111218176,5929),
    (1760,1873629066524594358654017563368429984598826754132814629297140451029764438212608,5933),
    (1761,1873643077069796820349986645828673618227495802038715539480031762055421613735936,5937),
    (1762,460518285001610737822632614446641808838731226337814404884307461686870016,5941),
    (1763,1873670849700436680878305887629010911508026776476291900930809684056782588829696,5945),
    (1764,3436879183039204043192632011980868945480849129648502634001844920687275918049280,5949)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1765 (n : ℕ) (hl : 1765 ≤ n) (hu : n < 1777) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1765 12 [
    (1765,460528543079339683261079376571366744591321555243559219017222113077436416,5953),
    (1766,2394779394851503227570497601429840255471446064793588123305344751934320411205632,5957),
    (1767,1352664726493949550189892408959826313617907184667182330229293114156547790118912,5961),
    (1768,3147458053052721322017390227553747884030469961104244974519361136757286145474560,5965),
    (1769,1352691753737698572820059310027484130569639816124713608100101594892711496105984,5969),
    (1770,1352706012748784083619576037693157464886005848620052646188676788225371326562304,5973),
    (1771,3147502072400705323937996984712674411700238959791262962485851712899964566847488,5977),
    (1772,1352735027695717936195305738974969038113140334853998237515422864345786999775232,5981),
    (1773,1352749038244231152868368854080315959578065267568258815177828591953312477831168,5985),
    (1774,3147542861711564111105862501358337097826825510191099597810161791307288955371520,5989),
    (1775,1352776935111478722957820947118031605531664447308102023848573182059233161723904,5993),
    (1776,1352790821428320744032815411989321249499322011344828075083150316290070327451648,5997)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1777 (n : ℕ) (hl : 1777 ≤ n) (hu : n < 1789) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1777 12 [
    (1777,3147586135656103493507515560411073455476296099604871445521904786125970159173632,6001),
    (1778,1352819836373066075110264321151983048546158980482610966042388296656025647456256,6005),
    (1779,1352834219622829340061221058780464314612390498504984936022004295399871865585664,6009),
    (1780,336347569893932119495277786813814454290131617415187287422142611063947264,6013),
    (1781,1352861868022242292005800699038627968851105167295708814506695265870079253045248,6017),
    (1782,1352876375492885530336341290199710993782419562471154250011278818605053814906880,6021),
    (1783,709052071460666859619135916100446501083259844243590379238132463230287872,6025),
    (1784,1352904645054258113601705631655326716986493581982062367205478858012888692473856,6029),
    (1785,1352917289057053902901297108772698104639979152212501589078658175845134825037824,6033),
    (1786,2626649692529687340165233825574557766161512627210702619772497530651686463684608,6037),
    (1787,1352947049390582402188434992726807815476769866340855641514740494933836126216192,6041),
    (1788,1352960811481282124443663131734650010073993740987887015282464428280604449644544,6045)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1789 (n : ℕ) (hl : 1789 ≤ n) (hu : n < 1801) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1789 12 [
    (1789,709072261805595474746317810454089751533319782766053392296744944584990720,6049),
    (1790,3437247184235117060486935392776937616694635252127721873189905772548442638704640,6053),
    (1791,1353002097736323991898735769628323529958369222741050630531068655488753765269504,6057),
    (1792,3147797784670263689251958622031254905297210222570178406416549296496449255833600,6061),
    (1793,1353031485378949376165449727224124096765865920860314097908899874176084574846976,6065),
    (1794,1353045744388616462057740899521215246071725419835450043626170428063457376100352,6069),
    (1795,460629494808853006761063640504420243588963084120499220414498999703871488,6073),
    (1796,1353072771630710107963205276185481405224344187219919584622744227182880081641472,6077),
    (1797,1353086906410716804635807234202211693787302771887593714041976338311169851260928,6081),
    (1798,902351983104363759526044659671438798141479084426364256562919710334648320,6085),
    (1799,1353115672897944831721066424508272481687088990224654411909692290516133352341504,6089),
    (1800,1353129310750114896567328841395039800181667191295325673772312896014481980719104,6093)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1801 (n : ℕ) (hl : 1801 ≤ n) (hu : n < 1813) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1801 12 [
    (1801,902362359659259609521690799349607410933990585203976170037482145079074816,6097),
    (1802,3437416925825180336932535654449419897122388747907743716353965540081898713464832,6101),
    (1803,3437431060600102425432410675247571421622490353656658596539590689319693014753280,6105),
    (1804,902372528879827200565699828253588555933681301031735926268572469830950912,6109),
    (1805,3437458087843821829008792105519962914435902612412307382267454405656701669875712,6113),
    (1806,3437471974157501190627485253442151327482217441521765847654737163754654510587904,6117),
    (1807,902382550004646453201642572234416728571424561648956289307838572304580608,6121),
    (1808,3437501113335424999717608751954376154900326970061892191058876210971724843991040,6125),
    (1809,1353258387233882533382174820956654771213031316508006782127019548991186673541120,6129),
    (1810,902392600748822361544373918192217409508599155993667351544982459977613312,6133),
    (1811,3437542772288376540205076678196252338318394319422766592453447280324570763419648,6137),
    (1812,3437557900918053702182268325999807106124860719996627242076959841088483131031552,6141)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1813 (n : ℕ) (hl : 1813 ≤ n) (hu : n < 1825) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1813 12 [
    (1813,902402533017163679633912327864766784340031408443827154495025673660284928,6145),
    (1814,3437586046242848192956720395954475707676159904659294765236751940356769361043456,6149),
    (1815,3437599435632534821274926873571123215705097822133906560500613742700061365092352,6153),
    (1816,902412820712840070407850019731327037664937581924527014375399726157750272,6157),
    (1817,2395499398980339763930375081617668259889180865484567184135821837277604937564160,6161),
    (1818,1874449256427168579449287650784745702591831845550587722541173704633302393315328,6165),
    (1819,902422752980011493558940160307789490100897325850318615109202159929917440,6169),
    (1820,2395540809470156247345174109028708438395549448187122904215952809831133947764736,6173),
    (1821,2395556807721972770038489546689959812130931510170522519990325100550772418011136,6177),
    (1822,3148222324974378894154618836492649065633503614308433063991090576612202859708416,6181),
    (1823,2395583710737272495339062548152485821765833727379178976141896287347610508165120,6185),
    (1824,2395597845513879580435016622295349682782121961707685650483864355450102584090624,6189)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1825 (n : ℕ) (hl : 1825 ≤ n) (hu : n < 1837) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1825 12 [
    (1825,3148264108153295017235612670922805965537287196237853714454767966926414138138624,6193),
    (1826,2395626736227575717412286462260101526793767539070143390357390644909318114623488,6197),
    (1827,2395640746777744311939930152424410471434175976886551077903207325279646963392512,6201),
    (1828,3148307382121483600459721714569186797226417952413789773411429287116384692985856,6205),
    (1829,2395669389025172349962188084891578040809269563239277020919765376441564289941504,6209),
    (1830,1353554472209360893333849817896650163365595789307594111048448248175004007890944,6213),
    (1831,3148348916835935100498595246679044783854550568803420249990909156331821976010752,6217),
    (1832,1353582617539565804685588469422237530641217259510509850386740256849127058948096,6221),
    (1833,1353596628086364406605628330383788253985789254057961142267962425210213914935296,6225),
    (1834,1585198861867413517843594957982163102510668967720590836306777116506358287040512,6229),
    (1835,1353625270335477441581760578864746168147280975408737148402301410383335206289408,6233),
    (1836,1353639280883694467526308283047853982939322214065604562403680441597547888369664,6237)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1837 (n : ℕ) (hl : 1837 ≤ n) (hu : n < 1849) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1837 12 [
    (1837,1585241638896296299065230491547226603647064609115262573016469920855955704184832,6241),
    (1838,1353668047372755586667238165890712903960884149844675429167844819186142622654464,6245),
    (1839,1353681436757476081907393663235258625636462494776078650323190065530527388147712,6249),
    (1840,1585283794774895952834133701290445348375698010550534924481311562055749038751744,6253),
    (1841,2395838633685802855125538967268146586612241401864390009035500174889152749322240,6257),
    (1842,2395853265389920762037987700521694160597212579979937616934047969588975296299008,6261),
    (1843,1585325205261401681551953989659511383536713161341640217790184322771636873019392,6265),
    (1844,1353751737963914410283527708747091214817779592955589447905029906740902021660672,6269),
    (1845,1353765500053254946190266410599656176147333132473523493331774490173382982918144,6273),
    (1846,1585369100376355301835934206479171747068011942167370837041469783381261014695936,6277),
    (1847,1353795136151771874452586816537819022685321254234185716532057389092774420439040,6281),
    (1848,1353809270933493187748004299648958498372900914273900018251234100140224809148416,6285)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1849 (n : ℕ) (hl : 1849 ≤ n) (hu : n < 1861) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1849 12 [
    (1849,1585410386628116031575585167996259093225096214760563274592411873162233808822272,6289),
    (1850,1353837043565758807767599826503762869035061353817130869463515006680664918835200,6293),
    (1851,1353851178347183930200328954981624736243552886715774761869088265315129804439552,6297),
    (1852,1585452915219197948378767164149039585864901954801658256700100005773339377319936,6301),
    (1853,1353879447905245755953434800412695408198795196506980783578673693930249829933056,6305),
    (1854,2396023131204648675312511245424696504990607128933075328647842053199890601656320,6309),
    (1855,2106559845341547477866155702036164031214455253443096418134476257336932392116224,6313),
    (1856,3438179582744695802524798074749674050874803393461486673707432682471661574201344,6317),
    (1857,736908400243889162330450390083430775117343629527565728118961238434660352,6321),
    (1858,2106601876991905169507811442473093529299040395867520560190475988916018045116416,6325),
    (1859,1353964505047769376998169220210354794568120504888897632288308693887512916508672,6329),
    (1860,3438235128011267466981618021895249907568115523821492791116131564558304238166016,6333)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1861 (n : ℕ) (hl : 1861 ≤ n) (hu : n < 1873) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1861 12 [
    (1861,1585580500917625880232397356009593381376185143313406480510513965340766452719616,6337),
    (1862,3438263397569358911983883054718621960170623883646910264314558301332622020845568,6341),
    (1863,3438277532349395229345455194514463957833113064019058166535311792238080304267264,6345),
    (1864,1585622905262464011400318188582723270230395488727516550304017174610187108040704,6349),
    (1865,3438307292682686774864507599521176129103514874394043911720049131106925741580288,6353),
    (1866,1875126980444463934788157047973934437621226690512783438923567865516105835528192,6357),
    (1867,1585664067277320843347037709964368215260665700193249856653916626771767062421504,6361),
    (1868,1875155871161411589122996102385636367746763706534355074194927886208909795532800,6365),
    (1869,2396234531741071598745670542324138849414187156545644061744322756234097583144960,6369),
    (1870,1585706720085264408354077205340715095439283394370954902388619033646922036166656,6373),
    (1871,1354133252777815253932300184195398035704086358140157620718134567757556272766976,6377),
    (1872,3438404869596246134338033582689328231188700228727547590684434443938708978728960,6381)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1873 (n : ℕ) (hl : 1873 ≤ n) (hu : n < 1885) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1873 12 [
    (1873,1585750118271348019399689085909863584025191864324203385060463089009555031908352,6385),
    (1874,3438433387615698782063132648650526162992578147530299137863529353154808909455360,6389),
    (1875,3438447273936118131539693447019444229459099169367551530427174345114056741208064,6393),
    (1876,1585791777230595262755060422776564633572364845098769990439113321600701491200000,6397),
    (1877,3438476040418320787319282704020562908162827017015621189391747031869506133385216,6401),
    (1878,3438489554042574698284277320682399705755941991897689790425615987614188835422208,6405),
    (1879,3670091539374205682474011289583470548646397077211583701342835455675941070651392,6409),
    (1880,3438518444756152358066394876023256598170869622286677168543260203781168306536448,6413),
    (1881,2396403527940666709523969605804215501793687694852644804713990800824586132037632,6417),
    (1882,3670134067941756878870826712215935250609155812820677177063580980617845416214528,6421),
    (1883,1354303118592720880576197451524228583717432835575876326780961036554183864180736,6425),
    (1884,1354317004909770235570654667838067111489025108710650021130844391817809572282368,6429)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1885 (n : ℕ) (hl : 1885 ≤ n) (hu : n < 1897) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1885 12 [
    (1885,3670177217666508905944520302163271478497319847933025450599447103703917701849088,6433),
    (1886,1354345647163612452493134634489486739111389322946880678459448923054077507305472,6437),
    (1887,10051605597168585670578184303880724842457576588813396446024830375134162189424636649472,6441),
    (1888,3670219373545078939856169254692752480759705476845712403984739295603620105773056,6445),
    (1889,1412286829445330317812401740261492202255638021926490135104896207095639650230272,6449),
    (1890,847448265651599772426740786095319155415491730029007912655179441668546560,6453),
    (1891,3670261529421963976241158375813375516378597330405433850021601988935979087593472,6457),
    (1892,1412329854938559246572684867891058677806325225751956701685351547385514478641152,6461),
    (1893,847458494109478525763661657014978026079074542082360719719947013815640064,6465),
    (1894,3670305176069231073092882556175582468014490533310174881177010798576859909169152,6469),
    (1895,1412372259280205097341896680863944806146989847994073243114711205785821757939712,6473),
    (1896,1412386145593588268654993974243647677214956839599211150167877656722519347798016,6477)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1897 (n : ℕ) (hl : 1897 ≤ n) (hu : n < 1909) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1897 12 [
    (1897,3670347083493476081465934016200952364888155294506978070140985012955942222348288,6481),
    (1898,1412414290925359701120525078182219399011594174188572589919662002811446969835520,6485),
    (1899,1412428301468906783460901404506828318953224785039967147201548428136656038297600,6489),
    (1900,3670388121277254100554497868835966444699027408131409877752480112452183372685312,6493),
    (1901,1412457192184139823336955879818003468150819127247650093162681831526728414306304,6497),
    (1902,1412470705805319931295336887477967885805700108252947297959364499947889361199104,6501),
    (1903,3670432140630293091601109164385885886530177023021978835452043694018362839515136,6505),
    (1904,1412499099601378271993803937225236387425060208075480119516296880515235378028544,6509),
    (1905,1412514103996103102243258206478206153307844920048470383105509814790664770699264,6513),
    (1906,2628344996437377748520740544466342630601564451184435026428931672771345880489984,6517),
    (1907,1412542994711780427468641069855766460553161179315145060818333609175564918423552,6521),
    (1908,1412555638717679640193899958741666429492957246133673148742823600000094668808192,6525)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1909 (n : ℕ) (hl : 1909 ≤ n) (hu : n < 1921) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1909 12 [
    (1909,3149451305417217514944145158927863925960307936189502151877528863039666105843712,6529),
    (1910,1412584405199586105611399532944629043590671374315980691057337421057464594030592,6533),
    (1911,1412599533829470601522177817790373993903750584504250757987463649175949466107904,6537),
    (1912,3149495076301062702399728338965237673498757942826541784352504982487592388386816,6541),
    (1913,1412627803392409702964435610276549221746947444204752692518982444386215560994816,6545),
    (1914,1412640571626787832193121939745927373563567756146434375692069207312910198423552,6549),
    (1915,3149537480646019307915350254317495003662944850310683772262832951088794367926272,6553),
    (1916,1412669835036234739420112261804367626669822901760900848604247085461792572465152,6557),
    (1917,1412682851730022500880297370214168891601965431975942998507563392239643906572288,6561),
    (1918,3149579760750583545038093561457923921100537040977005501194687306380788657373184,6565),
    (1919,1412712115137665934738976095511340849219436039660704080074332124186703559057408,6569),
    (1920,1412725007615957813613436188329354594841983875801524941024297313906768178839552,6573)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1921 (n : ℕ) (hl : 1921 ≤ n) (hu : n < 1933) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1921 12 [
    (1921,3670685200114020183375703295120991060657891830855211529625608316700998322593792,6577),
    (1922,6654020335648326041267032803184719917414657667723622489485884606082085585726661025792,6581),
    (1923,1933833055835162823217895307715312609777724041813004530105353180641808561987584,6585),
    (1924,3149663824036193190868759021808901815783518057748694675653652547881006436761600,6589),
    (1925,1412797544979191844767254985833726797266527476407077202759375697705931274231808,6593),
    (1926,1933875708632789075933413421014211939007383771715504572757989815788479046787072,6597),
    (1927,3149706476838755957693283592280045230404943349374797450405677428967719981588480,6601),
    (1928,1933903357030546649898655055549607171368921684012932112712931874378572758294528,6605),
    (1929,1933917243350551332008641597752820462473598957667544609917024437449097720430592,6609),
    (1930,2628683734218611152798766217592912288979067571853648947629570952125281977090048,6613),
    (1931,1933946382527175191166166690034212594183392107855043247793319916692228635213824,6617),
    (1932,1933960890009939218636408734569255400508544752947548565035122574276495012945920,6621)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1933 (n : ℕ) (hl : 1933 ≤ n) (hu : n < 1945) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1933 12 [
    (1933,2628727505107511331579693229638845887990487180678057249412983043169640648474624,6625),
    (1934,1412923639917169985762659362233512532797537776955608428267487869911409269514240,6629),
    (1935,1934002424729327235159387941163732692687166251762239038268911981551691701493760,6633),
    (1936,3149833317165191458159644993941373014294132531716134189618810335727812350287872,6637),
    (1937,1934031439679305269228106818705763894377800826374701610754100116871709668302848,6641),
    (1938,1934045450221048880244152500042141621998429516119138981676256927702691837861888,6645),
    (1939,2513015392932005802236423273827491010861266658038481938195858431582533770076160,6649),
    (1940,1934073844017521889627385261116255787857651321660488148844784372050596946051072,6653),
    (1941,1934087481868243908369791608138244497251174998272098981480126120831415787225088,6657),
    (1942,1586725914990541086990621997478127965644731716574953737980492436128427212333056,6661),
    (1943,1934115502960185733578499065610386967985442288702082756320565022396798063575040,6665),
    (1944,1413065111942579545531995796731966040361452791340612034405261909928374122455040,6669)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1945 (n : ℕ) (hl : 1945 ≤ n) (hu : n < 1957) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1945 12 [
    (1945,2860476525071164890184884968750355075161494200962404180872733773346950754590720,6673),
    (1946,833832689688088829141364807040592797608856808147123967787024423577804800,6677),
    (1947,1934172042082990135866808010504843045069923917857308345360242601650307035750400,6681),
    (1948,2860519426335029621053457223091779088669626705282772276736783260680815297388544,6685),
    (1949,833842533096787767614357004624133287216716896971194370306506788122140672,6689),
    (1950,2050003250738209562695750303097003275962790326946594483670407958983350621618176,6693),
    (1951,378335054108340998089584864855185333320294222945999894123382384078577664,6697),
    (1952,833852939271547934160029014345963579916528720661852965201228632198381568,6701),
    (1953,833856161169118866553315314111176405239470762317794055326432771059679232,6705),
    (1954,6170238671797958113763173525592074633915028337597559572216892934175907162653968449536,6709),
    (1955,833862782681487385248284493744793803545916458671514630354807807036923904,6713),
    (1956,3439592812555515966874452687196717175241719478833777235480996242616870786465792,6717)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1957 (n : ℕ) (hl : 1957 ≤ n) (hu : n < 1969) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1957 12 [
    (1957,378355185214932144919573074579720362085633477669997100987111966624522240,6721),
    (1958,833873248094271165088376319823090541756832782236911559332531233870249984,6725),
    (1959,833876529230006161221489374237987633789106384199628461227691750649053184,6729),
    (1960,378365265578871150520194618952063653527378712898192457803192277414551552,6733),
    (1961,833883239599183731969263064016308896293317933907757912645840186125254656,6737),
    (1962,833886491118401677511347488420306961818303506708371133638826249690324992,6741),
    (1963,378375345941325621335162248148363062124393579183827532339289458995396608,6745),
    (1964,833893468060099818170482442481184964822300791785389354932014142869372928,6749),
    (1965,833896453005768533340889483058003768128589850413430765531026649587515392,6753),
    (1966,875311489083477120694574049100773814696775269460179709192956087879557120,6757),
    (1967,833903192993640524917156320998360974790266632063434076222873640135426048,6761),
    (1968,833906859177406625543843710410732370844854741133941816329028603438301184,6765)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1969 (n : ℕ) (hl : 1969 ≤ n) (hu : n < 1981) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1969 12 [
    (1969,378395950953402681433205053567874618859129220814235028439140516023721984,6769),
    (1970,833913599168048388647341178749048434938790084583806896522500673008123904,6773),
    (1971,461222755291811106826836852317040756007416015646108781689904980252434432,6777),
    (1972,820116813510892980982348033498013309860459898609159246092983557205704704,6781),
    (1973,461229436041018435692313449517337339730394422468782656610018645263081472,6785),
    (1974,337001105222800864774238254504966909458283729913945716040646404426293248,6789),
    (1975,2397732086707743375215341228928003539797373860406391405465592594048901375311872,6793),
    (1976,337008082163180813779915468656976967498550481874742007005893048006500352,6797),
    (1977,337011215205606126859991840838056072962819224186399464015270988017319936,6801),
    (1978,2397775609126975845029176053780386556738472575241671363504486456174654297317376,6805),
    (1979,337018192144534495533195113438891525141716543833679514082438025478012928,6809),
    (1980,1413574336688119715783317081852211431479047085232844697014883915850099462397952,6813)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1981 (n : ℕ) (hl : 1981 ≤ n) (hu : n < 1993) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1981 12 [
    (1981,2397816895380184620745571208752930769811601042482314946482728400260667748253696,6817),
    (1982,709722308664633217535062727758645964404131525761358382002025561725116416,6821),
    (1983,585494274036256736287797340783133652291590683058404042391020111900901376,6825),
    (1984,2397860542034073228795919157795795983158304452589244059943109530855605331591168,6829),
    (1985,585501162119503577885468129467976679209851914763231679634560781927219200,6833),
    (1986,585504561734364719931268199292738913276383472741786720840639583208579072,6837),
    (1987,2397903194835217569395026782838312029012305793738369855489871392996438371803136,6841),
    (1988,585511331339288885145908415555032956372108219973266951455382332259147776,6845),
    (1989,585514790191728750344466955447716919938774003118442562916487402372505600,6849),
    (1990,1355816547572442567072889397038985464460399053500943843994931480531906830262272,6853),
    (1991,3497987177086853251072390022342708588685489169523252174210136940009722873380864,6857),
    (1992,585524900176133889318131320125109136402893134791260748746591389312884736,6861)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit1993 (n : ℕ) (hl : 1993 ≤ n) (hu : n < 2005) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 1993 12 [
    (1993,1355859200377104998473654648294760068604104661136890199206383492110982477881344,6865),
    (1994,2455901026755255256075528451200683013095895460238744884306597436584274971222016,6869),
    (1995,2976980060025403712831838678774363851132910678057978422895121901048162012438528,6873),
    (1996,1355900486633683765528894948364815950759683040094945049438313426815818777526272,6877),
    (1997,2050666467291187000288742502477295216713649258048419071693400527618141815054336,6881),
    (1998,2050680850534062181936363409729077334378031995446232251917717022554923062542336,6885),
    (1999,1355944009056108514212179774967176648024788820171408806162062501989435048378368,6889),
    (2000,3208634180712471432364582814906560649326732001166465771981310889592904764375040,6893),
    (2001,2050724497182836561744877452665295639428995955785322763255727769522899935019008,6897),
    (2002,2398114595374358867035592411151482625349320384253093814945892229423179611234304,6901),
    (2003,2050752145589078358476426912927735115744960914554414266219163592953375734374400,6905),
    (2004,14915214412560709140754022750919677996507361997801993705903754797349864818671818342400,6909)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2005 (n : ℕ) (hl : 2005 ≤ n) (hu : n < 2017) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2005 12 [
    (2005,1645510932000155639728338047490967224868602230239000658004681529828860955672576,6913),
    (2006,3208719859006489275451300414001523451989225060525266654520885034790896016637952,6917),
    (2007,3324524786040658083515565848111791297998045490263964553719033693657719918174208,6921),
    (2008,1645554827115316593945904860384015915678516753096376704201940546579325340114944,6925),
    (2009,10544501143319725980359041947962607665148713591605134610005105081810688627898948345856,6929),
    (2010,3208775404264576716789509758656982006094904856415718285455999697271940184850432,6933),
    (2011,11515954971502390753517384905054510911679708904788641154580257980143428976920603140096,6937),
    (2012,3324596702245838914020624673112360068061433578063629025069749616272342417301504,6941),
    (2013,8359240992458895831979223505960289812950592675279317649142150954219830957342877638656,6945),
    (2014,1645638517706564273983635374123594330674068496671033175130249484287449066725376,6949),
    (2015,14915862906347674941312555950193866262851123320182646017755656947944364531918729502720,6953),
    (2016,3324653117139249499342252406701218206565717667505759772837705611124419483590656,6957)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2017 (n : ℕ) (hl : 2017 ≤ n) (hu : n < 2029) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2017 12 [
    (2017,1645680673583271594713600778476265965881519167797057016125814317416960144392192,6961),
    (2018,14916037115581145195015655080614000142314044639178405932772775517923805303584624148480,6965),
    (2019,14916097964330858338432726443467777753119205017017045554116952517662123642635009769472,6969),
    (2020,1645723326384415936933769815748495101460227391150198932695255137950620883451904,6973),
    (2021,14916217056522535782195011109098129412561705154855044723622807152524716301847976968192,6977),
    (2022,3324736807720239101989216024829159964991651512073659509523251650561199829934080,6981),
    (2023,1645765730720384797029654956738778252685830010286199458238143901677388372066304,6985),
    (2024,8359904770765682848961606525144723218375269577926558895441015366115292981974801694720,6989),
    (2025,3324780205926750009048068857964539087077927842713908415213406209024460109234176,6993),
    (2026,2166873778939063243752438548017727431945994472972284065590156702550670104887296,6997),
    (2027,3324807978546529536483489376153210744574533895132915069266888988927068316557312,7001),
    (2028,3324822982953799695345398572208414009480764945351774203216635224675548241248256,7005)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2029 (n : ℕ) (hl : 2029 ≤ n) (hu : n < 2041) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2029 12 [
    (2029,2166914816731177388089614005168592404064643382810747165295411924957708146843648,7009),
    (2030,3324850010202899900910572294258759468191281197955800261958586944951642930348032,7013),
    (2031,3324864269217266548565548312229076686511796375802164581048363704791466539900928,7017),
    (2032,2166958463383469857508705766319110015688041499987921911658480582966041398173696,7021),
    (2033,3324892041845559917672764927974740217695428786227791723691692288297818865524736,7025),
    (2034,3324906052389047763998985423426603792578538338580862241696866619252783423717376,7029),
    (2035,2167000122606764596369048845731596968568511474655560729787248411602121046310912,7033),
    (2036,3324934197713263038289722777707041407174913464454443190225100815485345582432256,7037),
    (2037,3324948580960028193112585756831916822099987305726039773734825931282241343782912,7041),
    (2038,9817733775083389499692529014986693370307807294692765732126367615423827387480649334784,7045),
    (2039,3324977471671920856284500227124875741801621467912240564512888303534668886728704,7049),
    (2040,3324992351838120697516921378617387892006530355814305499279589716897609833439232,7053)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2041 (n : ℕ) (hl : 2041 ≤ n) (hu : n < 2053) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2041 12 [
    (2041,2167084806784079531215192810584393083205516705836651330484285920864727839391744,7057),
    (2042,3325020000239857101177710606350887494137875148124391332693756133270328208375808,7061),
    (2043,2803968988069779263376725792608196103221726957467878228793543857847209401327616,7065),
    (2044,2167127583818254253810290663825802446137719359418930611044524565667252946894848,7069),
    (2045,2803998499950430781997241339165627287843881147985536047341652530835400576917504,7073),
    (2046,2804012013563274762289541828902330321251429350382756991196726057177483947311104,7077),
    (2047,2167170236872417920093483319034031420351463721873634385244562373693144896086016,7081),
    (2048,2804041028501517058581234993592436444787548777228731007605418330985113883885568,7085),
    (2049,1761926235931152961580102051064492709089750973643680973230483059217976816459776,7089),
    (2050,2167212392742651827086027207544386487814765841409744257908003890163691941691392,7093),
    (2051,1761954008560167063375104279477931331738460861352243715561494098406650000662528,7097),
    (2052,1761967149490720503804521821489074179530937975422748030205339366954258687508480,7101)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2053 (n : ℕ) (hl : 2053 ≤ n) (hu : n < 2065) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2053 12 [
    (2053,2167255169776737692900320075040670918769349929425747202566193072670835496148992,7105),
    (2054,1761996288672458590773898895669155125743039329208419044335806576712487570325504,7109),
    (2055,1762010050751126383325444582596586599023499506236180760807419701445351014965248,7113),
    (2056,2167296704499643796672901607151191693961307152510328356211663803581008425197568,7117),
    (2057,1762039438406807202864544012428604570799085342081824194891042392264929884545024,7121),
    (2058,1762051958168779500772984303559506350366274337488202620332648455907338261282816,7125),
    (2059,2167338487677171115162151680020063315301483356653487775832611440708174922219520,7129),
    (2060,1762080973113702545186852829922373265084462822311989513985538072536952735416320,7133),
    (2061,2283159882154651353217239709995614756098809297172130626128412794801604724031488,7137),
    (2062,2167381264705816942931125865432493385878239990632350806575366222027752981110784,7141),
    (2063,2283187654792120059880536083815345686056627724391703743562330394744846943485952,7145),
    (2064,1762138009163840054942269530913874115308792137926193664361076698800876195446784,7149)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2065 (n : ℕ) (hl : 2065 ≤ n) (hu : n < 2077) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2065 12 [
    (2065,3730617743367723418865220368396197962716655576112658111411421631028935658930176,7153),
    (2066,1762166154494594564485036358817747878700399466549087422145695952617528827125760,7157),
    (2067,1762179916576260466755879473103548155575748275462699558262383547618531862372352,7161),
    (2068,3730659029612684925409204905267747758285622172392503960029395999782117745319936,7165),
    (2069,1762207937672003406610850965459397538922459448593899290023473894827504295436288,7169),
    (2070,1762222445146253592282186185399942631921237381323115111823672343583624912764928,7173),
    (2071,3730701309730936468764172801103121056105936391698500069163721413204852926685184,7177),
    (2072,3325443919408113676249635058791103029493254802193282298999360063669497317597184,7181),
    (2073,1762263979866115513793618334050622785586350281750577533907260185769662312914944,7185),
    (2074,3730743589832456521322069944722833195429594235234774746293001157542752734330880,7189),
    (2075,1762292373653985823751298926872702222085746486005618779230432488465598522286080,7193),
    (2076,1762307253823897923279160208202778420181635383943969579524868921178590456463360,7197)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2077 (n : ℕ) (hl : 2077 ≤ n) (hu : n < 2089) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2077 12 [
    (2077,3209723456068912714538296751095725717620330534467209005685281369931053747666944,7201),
    (2078,1762335647614440533582634151664761529738358571752112495133118285415432249974784,7205),
    (2079,1762350403548337306516820407055421151622625420122596406379104565310535619985408,7209),
    (2080,2167636311892610385948057293684965917765763635377733172434345151939786878926848,7213),
    (2081,1762378673103460260057165901135833172711207109146883880216307918384038005522432,7217),
    (2082,1762391689804679122099825136263803698326502488580079637319230808943524194394112,7221),
    (2083,3730872045150687200731599365768754447764553788559181777795894424538227365658624,7225),
    (2084,3094025603327782387849603421530931228005813615847631056372383106241440768679936,7229),
    (2085,1762434218392627997140714257339430082644706570736924881069579484543192501207040,7233),
    (2086,3730914573720278823970573451903212259257744203280964292001601276605437190021120,7237),
    (2087,1530874678728726081425168745135168407358213144409669834742004706672469233319936,7241),
    (2088,1530888689278894676613476925829682679015649841181396162593654586884064363094016,7245)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2089 (n : ℕ) (hl : 2089 ≤ n) (hu : n < 2101) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2089 12 [
    (2089,3730957226515894269313575728476853863381890379203881319256802967669374397251584,7249),
    (2090,1530916461913289577472141862605346138719392584646450218621178596616385025302528,7253),
    (2091,1530930720924286230962007590074000640980788574068061559440284418127270886416384,7257),
    (2092,2167806301925499900577620463932563415148769502085281544507896268307617561665536,7261),
    (2093,2573089160165566621274734977994805501337049447113189198620378174467989962137600,7265),
    (2094,2573103294944214130760070288675731506240147166013197630311667806978382484111360,7269),
    (2095,3731040917110837751445401639277330440901597364481835511093076864172958625628160,7273),
    (2096,1531002512906665136229365880965612180057172455629556648876759324043398497910784,7277),
    (2097,2573145699285178744305983292306728841894247992443127427982721545193506301140992,7281),
    (2098,2862639684633443076704887225184940407853016545655497465088544205482420500938752,7285),
    (2099,1531043674928587764336426629075641496658493047864575366096965064965297560305664,7289),
    (2100,1531058182402897188545312955587379259033517065942618264535127383985146871619584,7293)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2101 (n : ℕ) (hl : 2101 ≤ n) (hu : n < 2113) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2101 12 [
    (2101,2862682585895474713946158835000526589314782597002199485618413445039798394683392,7297),
    (2102,1531087321582920660942917900038294763605761000120105194269218931498400493985792,7301),
    (2103,1531101083669806103662521926988170740407518106541151235315694407445281664802816,7305),
    (2104,1820596187092879440949527870101726292015818478437300718131377504401066362585088,7309),
    (2105,2573258529061504885578575647135078628142250990612273401834152197034736548675584,7313),
    (2106,2573272291145316525778042138562611238297088204532238560377133444665802922008576,7317),
    (2107,1820641973291179740110691397169789691786891020879233958879454674743607321108480,7321),
    (2108,2573300684936912256834171230577352537124358521883149321398297166174813629251584,7325),
    (2109,2573315068181235483210961727388885842916321626842204468131518097199016035983360,7329),
    (2110,1820684874560306794969434846617931023644145605628698552001430410466435180634112,7333),
    (2111,2573342095424688315901958888529270441586362568262743503498956955496248010170368,7337),
    (2112,3094421252928252203185963648981210943969353864936864311618868250538336777420800,7341)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2113 (n : ℕ) (hl : 2113 ≤ n) (hu : n < 2125) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2113 12 [
    (2113,1299658128920096576719662225694254129644174196326753792343026654910004008009728,7345),
    (2114,3094450019417017131133087580060476981996212632733303974109869791696473018949632,7349),
    (2115,3094464402658148077498780296146729313370960196274713400284359935669070187028480,7353),
    (2116,1299701278658743245057659855173345867305514590625550051416368472302580853366784,7357),
    (2117,2052363123695276780617650230414333431375346522296631908671830475068568865292288,7361),
    (2118,3094506434298366166745482705541764762432963684249857313650830812183203648962560,7365),
    (2119,1299743310298872479511044304876100343833440527106028165272476466470288957145088,7369),
    (2120,3094535200785742289692067380688740937693571757080237152061475772034230381658112,7373),
    (2121,3094549087102584311929895214230407614707023703350166366312366294455725228572672,7377),
    (2122,3384045833149446598967891796157777938648361442079581132490870301904494468972544,7381),
    (2123,3094577605127151187762654113419162207926892353288850489104831861384025701974016,7385),
    (2124,3094590373357507702535056212146508836498708535939921519071729023572402175156224,7389)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2125 (n : ℕ) (hl : 2125 ≤ n) (hu : n < 2137) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2125 12 [
    (2125,1299827249360024820892789714064572633231593419577147251551194724646996901355520,7393),
    (2126,3094620257926373580589254763920247185433943529172896771635073275559784384512000,7397),
    (2127,3094633026158355853639099777615247019631267398302590122424720092554519594680320,7401),
    (2128,2168315154006708558640526771925003796404257838814713279948709320103697781497856,7405),
    (2129,3094662662269082427647736878157332704653092358466215489278983913170406042222592,7409),
    (2130,2052546751597097470684246397417574291688235903575416031784597994442598986448896,7413),
    (2131,2689422208382160337920924859131886402538863867098429750546141569069045479391232,7417),
    (2132,3094704818140793997394576436011489921586868266403586998053773877976243145973760,7421),
    (2133,3094717710608291364660145284516611922058166168162793777243183196662691311034368,7425),
    (2134,2168399093060558151033841623812861819821526369910880672788961439464192734109696,7429),
    (2135,3094746104402575851826368032659071882005496882454937017199228994024865806745600,7433),
    (2136,2052631932969192622280811502857182843024996338984346381296349811767545042919424,7437)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2137 (n : ℕ) (hl : 2137 ≤ n) (hu : n < 2149) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2137 12 [
    (2137,2168441994320993650045592037389536260154887091804701913723075314893231909625856,7441),
    (2138,3094789751053361038683343104866143588222855401036054483355765033119073366802432,7445),
    (2139,3094802519283924886755344284753364171994851486306796466418871331287216393691136,7449),
    (2140,2168485019824776845043595306536812115104698913350390362646578451965064187305984,7453),
    (2141,2052701861479791321011221210570757676371390673758672378023267032000727531937792,7457),
    (2142,3094845296316355375851996788585173475968842168059256862450882186821937199554560,7461),
    (2143,2168527175701454545507510376387446735471403053697856283000769229692670500118528,7465),
    (2144,2052744265819485604178919177618920581860021524156242298797954248508032621944832,7469),
    (2145,2052759021754860039860339564564801287240412209731201709735724871758692223533056,7473),
    (2146,2168568461954841036491318751368620457837150514144110004436123146173260553584640,7477),
    (2147,2052788036703271554760383384004384342853778765478757745377236599402769236639744,7481),
    (2148,2052801550322677808841281289197184785668934694277114591543630141640936480587776,7485)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2149 (n : ℕ) (hl : 2149 ≤ n) (hu : n < 2161) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2149 12 [
    (2149,2168610742062834504090705933899247807531068815760553042038893278842237376069632,7489),
    (2150,2052830068345618926157283552840961100090489829657085891244453627977513944055808,7493),
    (2151,2052844824283919068899250494798464283587465295193311692629375008481037011673088,7497),
    (2152,2168653270631007701196065247678174653473147122295130423010537744965778530263040,7501),
    (2153,2052872348455119677016330532752644806824718574382450396031930079681162655768576,7505),
    (2154,2052886855929281005885674605934316928312824706230671049124833400042753954242560,7509),
    (2155,2168696544597274332644445511998405187522421862298102717830692421491383008157696,7513),
    (2156,2052915249720550928674639279313657747903382011453357061234808098743097036734464,7517),
    (2157,2052929508732139964277493022082937785251407612853560828852040766607536897597440,7521),
    (2158,2168738700465438194495082684615743894395115983865403520286049278249554551103488,7525),
    (2159,2052956784440501706607512226741109207746992114588649520779106357174852785635328,7529),
    (2160,2052970919220271451505008678715001581144465639064213722946876393825085940097024,7533)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2161 (n : ℕ) (hl : 2161 ≤ n) (hu : n < 2173) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2161 12 [
    (2161,2168780110960546620228047779087203127610138096855612912675074631537200177070080,7537),
    (2162,2052999685703862913145099862257361453218703135169548271334823487390624921034752,7541),
    (2163,3095142375158443025190022600543478128210026989367809238543318506941565922131968,7545),
    (2164,2168820334341477615107480183742807996060422218264325689529090683876477380460544,7549),
    (2165,2053041841579299905167344587102864341345763433166154397948172829837478299344896,7553),
    (2166,1358307513146414160887815090448862796806322782379593184650149763060788753547264,7557),
    (2167,2168866783102757262808110527425007813170921410564017218294892085203667333562368,7561),
    (2168,1358334664625233992039136582409402326291547376941146640321798372860594263629824,7565),
    (2169,3442606529904877985029525317707521832077488477737470679387128822382851714129920,7569),
    (2170,2168905515713691241728104832986603610350839520834833268897441822625105388986368,7573),
    (2171,1358378683970262671340972604743039079725132804630211791700591975409796704698368,7577),
    (2172,1358390955282007252426581789508531702796966837893624729120631108823364427071488,7581)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2173 (n : ℕ) (hl : 2173 ≤ n) (hu : n < 2185) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2173 12 [
    (2173,2168946926203359630268651751315600436610292851062095811030274235172236743557120,7585),
    (2174,2400548897597698768798893916745729879095652100863946336319394928713103865667584,7589),
    (2175,1358434601939413946373032214140334849923129208957713425910016375059688353865728,7593),
    (2176,2168992629581177671820455844687342379151632179007377101720702898685837832175616,7597),
    (2177,1358462001877080649664149706995563638260719706175912466583649835523556678541312,7601),
    (2178,1358476757814169702299501955860506976795507290832902615253331510920197742428160,7605),
    (2179,2169034785454574235774152710370188166447433301071146845248545597135692455919616,7609),
    (2180,1358504157754291497220247453921134848743012803788320628091253096548294870646784,7613),
    (2181,1358518540998496246853054003503667986889104173052833899923723380075857111924736,7617),
    (2182,2169077438253915105795905173324746852473494265156362076298334878185755672395776,7621),
    (2183,1358547555943419290872249660789455329368249724289140848408997229368175789252608,7625),
    (2184,1879625595362153050390092073587872876117543812480655506220031029077743535300608,7629)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2185 (n : ℕ) (hl : 2185 ≤ n) (hu : n < 2197) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2185 12 [
    (2185,2169121209146007562635751422171601286182518063687810744670856547761656544051200,7633),
    (2186,1358590208742760164171433574938806556940086095988601470848414082283837139099648,7637),
    (2187,1358604716210181503484169164125490669633282723931245154913133482379259941838848,7641),
    (2188,2169162371171448279902223066760017809275952012597307201662786302330404317093888,7645),
    (2189,2748134232952592306146223285680859693585076909399849404680122355765953426153472,7649),
    (2190,1879711273658359416273664920081761310155146584427462926526912013968524672892928,7653),
    (2191,2169201352244658364002853065066386410010533346188392919011303743566669454991360,7657),
    (2192,2748175767678838782534981099424485976550099696741243957051975580632935356784640,7661),
    (2193,2748189902456982769733313200070730185589805218662599278359141262069956707115008,7665),
    (2194,2169247428313379518596225034531848334424720219823934220392338623786252627935232,7669),
    (2195,2748217675087711487643469747421398452109049227509471553541093339829830265667584,7673),
    (2196,2748233300646643706516646598274848123172583029324519167119973581777480304017408,7677)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2197 (n : ℕ) (hl : 2197 ≤ n) (hu : n < 2209) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2197 12 [
    (2197,2169290826497718894423465714889023169691982540588271499211028190543642545496064,7681),
    (2198,2748261197512117421847466903513068317819376515700533701105130418483570435702784,7685),
    (2199,9584447164202122983927937151321378944958833349754485816420228761886183229154093170688,7689),
    (2200,2169328441032158872144101137485680352051689624160217718445715009590998883516416,7693),
    (2201,2227238454895283372559323410778199701045807661061444961519345630070217751756800,7697),
    (2202,2227252465441963498388981285769853264228814446715477095493315862624784488611840,7701),
    (2203,2690438918657156024886823108599090663418260414399886540603314821414360066285568,7705),
    (2204,3269410159299871138213225036701674920178425546750154181367107027734241351770112,7709),
    (2205,3269424294072752800209120009229792941611893215939704376162518749062239997304832,7713),
    (2206,2169417418358093627050766890962570933835671452031690004780509431290503140720640,7717),
    (2207,2227323015104856132071751648713101155850203816864422187067442544747147400609792,7721),
    (2208,2227337025655024726400097084905277927810370501807986710651317851216789694857216,7725)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2209 (n : ℕ) (hl : 2209 ≤ n) (hu : n < 2221) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2209 12 [
    (2209,3732653027397919982032677875620485035929782965595610318710399980804659951558656,7729),
    (2210,2227366289073074332348034618075773017547013606370816027747687033105408064577536,7733),
    (2211,2227380051152067935118923815310268532960340733484424563718266906501645656408064,7737),
    (2212,1648433781039134295595995362811148967909807646737210444638498596338706701557760,7741),
    (2213,2227407699549499698448964440259519652676905798081102152153548675933455973744640,7745),
    (2214,1706359047776642842790052938396508341875588137574928401597725314700772244488192,7749),
    (2215,3211672440653123310377988624802680580221944633071862714788199385809932025364480,7753),
    (2216,3790643432824100670857089659848147229455188672061351181225325204492729905905664,7757),
    (2217,1706400706721199018631395114971510835661213247351849628378757670703258889756672,7761),
    (2218,3211711545954427260561719429692491771256253943036950298667699228177845849243648,7765),
    (2219,2748557530957293109664660653697023678840114142274434759327233204280771032940544,7769),
    (2220,2227507636861698466642283660472449876070769673885630484187674692691120209174528,7773)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2221 (n : ℕ) (hl : 2221 ≤ n) (hu : n < 2233) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2221 12 [
    (2221,3211758491645021202476558901222435180261001949970155420887486396915476693557248,7777),
    (2222,3269663715704398686972067180310146647594512187537033904414739087350861702651904,7781),
    (2223,2227549792737046602012403791902638253300866431867234484086744098028384301367296,7785),
    (2224,3211796603090092415921016632188467034548721957451180980577297970249024974503936,7789),
    (2225,15656815677927063529193931655299844203577223924031015371572245619759924804038749962240,7793),
    (2226,2748656474411307570474366946859475958192023167677368520891436933940550691971072,7797),
    (2227,3211839504368796306598764852892294380830053127732749823267375694747859940179968,7801),
    (2228,2227620715099267332866633870032625357717172256602459442530431157965959866335232,7805),
    (2229,2748699251443471488600894203932504118383409609602788545051210465361781907283968,7809),
    (2230,1648689076694028924654498279539444275287305087281658974937867668813786112917504,7813),
    (2231,2748727024079225577542097453359334581646355693193153599373316259397580523487232,7817),
    (2232,2227676633064930141443985740834785939343367694088417292056658238519324091367424,7821)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2233 (n : ℕ) (hl : 2233 ≤ n) (hu : n < 2245) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2233 12 [
    (2233,1648733413527725675707282268155809363077625339320210339081875657039458721366016,7825),
    (2234,3269834451147650512022776425342736431533590689662839194037272628848982536314880,7829),
    (2235,3269848337466355248113938259576578675535161294931107086234948950830988566863872,7833),
    (2236,2169837044630190222008943611599307133834747885173624918523856616819733434441728,7837),
    (2237,3269876731250766707463882939672834613733497301975420845677458991687866398711808,7841),
    (2238,3269891611420886140925330661432248021400531814972772961544018436386378524303360,7845),
    (2239,2169880442816451547257999812946176586205165118053697915377027948253687092518912,7849),
    (2240,3269919632517942193960013673804977492894120890248654735108573044869784138694656,7853),
    (2241,3790997423480103167825747533373013026631637413811316460724534168341144565628928,7857),
    (2242,2169922598694843864957532241257095110658562017748918769359837704871573382176768,7861),
    (2243,2227832985255433762946180842724993686488845654455680638149328139765159106510848,7865),
    (2244,3791040573205417956196347171162676360785497374124180573660557099154695594647552,7869)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2245 (n : ℕ) (hl : 2245 ≤ n) (hu : n < 2257) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2245 12 [
    (2245,2691029901525005716363114584672091092605033504471227609823843295144417887461376,7873),
    (2246,3791068967002983579795109397876307537759121868910127754960175662274418679234560,7877),
    (2247,2227888157834028019807978613153363184976288050392030443271899746204413734780928,7881),
    (2248,3733201357469739560270547211197197141835881126909201476249564508899491189948416,7885),
    (2249,3791109632092666207846742584190040961452190133009039752612237989342622246871040,7889),
    (2250,3791125381882884572757624610893362121399286740866323857402763712533285800337408,7893),
    (2251,3733241898338216398755296750699145435222979350472215129022149708348446129250304,7897),
    (2252,2227959328650810731267469634037457907005431369715860934182871263772555763949568,7901),
    (2253,3791167537757966135746055395943652916981058070674714001523144805751047781670912,7905),
    (2254,3733284302686098709773959221458411683968816771868314859118061496456776755036160,7909),
    (2255,3270131654217723429750927458964995452616915244535545156283922596391833630253056,7913),
    (2256,3791210190570707993454590549837570368149404812740250818891435391700214043287552,7917)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2257 (n : ℕ) (hl : 2257 ≤ n) (hu : n < 2269) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2257 12 [
    (2257,3733330875675679557751776845085991325444270312697295791300834511474069860630528,7921),
    (2258,3270173934324328091017459775979667795307054293161196724205015655100147286319104,7925),
    (2259,3270188193335709791403843809525602349002235665371655961215001320829224694611968,7929),
    (2260,2691244601107621949261467173448226334952560810311898877947481717722497306869760,7933),
    (2261,3270215841746710387836950276048896407801813073252958633147948192346404819296256,7937),
    (2262,3270230846141612933734366298505062167189279893110969104140936699891246422687744,7941),
    (2263,2170219056376390301530355836113385296961970044178124478158102116206222550425600,7945),
    (2264,3270259115699674759541612259021265447920220037660354884195071994697333757624320,7949),
    (2265,3270273126246591835271876705644327269799788081498659050470712751091420116983808,7953),
    (2266,2170260715335904111760828067549489976508221152569506817714982265963670250807296,7957),
    (2267,3270301395813078645688427886521902857390661202154592479264355609535583640420352,7961),
    (2268,2691353980428453322141410071443640166048953818470390502717322676345124919648256,7965)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2269 (n : ℕ) (hl : 2269 ≤ n) (hu : n < 2281) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2269 12 [
    (2269,2170304361983319306038445307185892089822709549916075210054261232610916983750656,7969),
    (2270,3270343800151058316638267450980550351177880706554811003912184888951682684854272,7973),
    (2271,2691396508989619957282578634592489956925125586169985144336327926646744669806592,7977),
    (2272,2170346020937570794365098108391617980245551369513079457523248295206729981968384,7981),
    (2273,2691425275471526420606664728599134493745024967928996542859595676533597338771456,7985),
    (2274,2691439907178955086581031858862998937384000677402557939124371942073486520524800,7989),
    (2275,2170388797966423955764788768746514700739286453808111418196424265971965926612992,7993),
    (2276,2691467555583215695423831803047507556615326762541598593532606469795181367042048,7997),
    (2277,2691481317670604663277890181826583049921989630610402684051772753756320919142400,8001),
    (2278,2170434501334161635940214147483990319898267330619005180273550135464276384923648,8005),
    (2279,2691509959920928790667471865051331940736896370098766227108428471091624933728256,8009),
    (2280,2170458947746003295989451605438034600426223166874756064404025935849742570373120,8013)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2281 (n : ℕ) (hl : 2281 ≤ n) (hu : n < 2293) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2281 12 [
    (2281,3212606578429711753130864406721032526678167657335451366257162624678701377544192,8017),
    (2282,2633660266770509869239596195495814007584396208140950461186806689501653087764480,8021),
    (2283,3154737933494852043256330840068601360041231554768159993105446296918948043497472,8025),
    (2284,3212647491992283984816577037157161663164287977150445290237055198970192385581056,8029),
    (2285,10560865348369708936555402057956453455271452151172403487328668452684229013983493931008,8033),
    (2286,3154780462072720555264470552230754525174777089448213978563594050785712894451712,8037),
    (2287,3212690020559894420998517695467148243378097057928399319217494745620441255419904,8041),
    (2288,3154809725471909385819422850600671965577262348633630868566525528827914672136192,8045),
    (2289,3154822369477986312734002452466783049909381957301914301330985108112398906515456,8049),
    (2290,3212729374327999611886845181312669826255629551758824442792137849051201068015616,8053),
    (2291,2633786237473417202313308521214214389943918399745806238903631992470782475935744,8057),
    (2292,2633801987260147101058230715782848168161287400779531435669373642002748272123904,8061)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2293 (n : ℕ) (hl : 2293 ≤ n) (hu : n < 2305) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2293 12 [
    (2293,3212774705009444880838137912426921585432849641295562594892046904710219707097088,8065),
    (2294,2691722230077480270232058716212277204453700851889596736718113088777712481280000,8069),
    (2295,2633843770442522076445701622553929350385639305195318703179310640108714074341376,8073),
    (2296,2170685628332311236305471957360279869265816215952475861138934458854881985429504,8077),
    (2297,2633872661157755114249528005138890364092298726885188583794776494364110996365312,8081),
    (2298,2633884932464681657251387160196079425563006205182647198825156942777450037714944,8085),
    (2299,2170728529596146348529055643370305777125521271540771833660596405284869128118272,8089),
    (2300,3676043123241290088826111476320793275676764935997446501077915218959273378799616,8093),
    (2301,2633928082189463303301186185088030830495284285568995592962219154452540924616704,8097),
    (2302,3212902290719401221290896402573120140315651367213586973665662171333571775995904,8101),
    (2303,2691848821932148395753725314122748687708311428402823215582321380788033271914496,8105),
    (2304,2691863329404743202478263653739197454628768900657198041094889209563823672860672,8109)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2305 (n : ℕ) (hl : 2305 ≤ n) (hu : n < 2317) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2305 12 [
    (2305,3618214233408558789133123005771867233695035099741220413794437645771877112111104,8113),
    (2306,3676126938067667815090832234568260663707199756609261557223516985982228638195712,8117),
    (2307,2691905857979537913723069628060839123893415768136885566414437463313187682451456,8121),
    (2308,3618255643898493749369586010088978672218373327123522123462239802457323699765248,8125),
    (2309,3734063179130903562139153487770061211697295412097757854134380087779262091771904,8129),
    (2310,3734076071599967450152088564822709115895808018811579622681888910403410095341568,8133),
    (2311,3618298296705963411178715440202411681076933800336913784328085421965951575285760,8137),
    (2312,3734105459241144790845403050907560604077914281773674251589490463636376383479808,8141),
    (2313,2691989797036727882806401667175363801044070489848038944306465843002124176064512,8145),
    (2314,3618341570667500861189977894941059596201682874208854663759691272868972991184896,8149),
    (2315,2692018811985435586468657872562610651619268587278526581225086390870039904182272,8153),
    (2316,2692031828684189481514554523686217678508134137304388970387927863755839675998208,8157)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2317 (n : ℕ) (hl : 2317 ≤ n) (hu : n < 2329) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2317 12 [
    (2317,3618384223468112060814723298168915542705387738182290644656668657875155077554176,8161),
    (2318,2692060470936168988088677833190626647464856264178781127852873147674232292327424,8165),
    (2319,2692078953813152264729241778402604702396823299616109735605451474060251176648704,8169),
    (2320,3618425509729953152677727593508216941019884959621180991499230298405078236528640,8173),
    (2321,2171038722172464252744203847416237727716923408009672368715852745137028224622592,8177),
    (2322,2171052608484399380878574934955067265988474218566229068022917591267776301834240,8181),
    (2323,3618468783675970207827607820116819164021218384884001233854396832968651848056832,8185),
    (2324,2171081374971597788924172766797205330824268051401241303959050980875012814249984,8189),
    (2325,2171096503601304569518106233521382848492608224087473114859526130644755061465088,8193),
    (2326,3618510318407745580318311125108481821342220940885919140837900817138895043010560,8197),
    (2327,1650059626216680056655875472450931523260872970256145999522539423567735083786240,8201),
    (2328,2171137168702782174603043209030633287317708920497873178656624844171950595072000,8205)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2329 (n : ℕ) (hl : 2329 ≤ n) (hu : n < 2341) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2329 12 [
    (2329,2576423919612301670371820238182533306290258925559232704743511808804547461521408,8209),
    (2330,2171166929053101408167237424069210192647693031528750196342832437330956421087232,8213),
    (2331,3213309866967120771845037858117770746825848810134013518460906349890133385904128,8217),
    (2332,2576466945104260270833178595041015646501290561911639829223158641213830785581056,8221),
    (2333,2171207842609085038716440695751780530333634610531820688828139057407228457795584,8225),
    (2334,3734416672864779336563974043012684741112157023917067859743022969467636177379328,8229),
    (2335,2055444450955942074389811029988570603662151147519275699810106318636893921697792,8233),
    (2336,3734443575887368651190876228012753236407811980214673126588364690390491276017664,8237),
    (2337,2171265872505838957826504746735222829251642971218997079232996871268367204442112,8241),
    (2338,2055486979531355493711415029793358817938230610358970052220284279466830852177920,8245),
    (2339,3734491073714037068322118358031004719158440094864221785857427985269547871371264,8249),
    (2340,3213439316153698397386055133055486726425797638120380570526471231095238852362240,8253)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2341 (n : ℕ) (hl : 2341 ≤ n) (hu : n < 2353) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2341 12 [
    (2341,2055529632334777213865429457881930670176388633481769882806632102257821383483392,8257),
    (2342,3213463982996915682929224110712936858537531288088899649009536482465252445814784,8261),
    (2343,3213483087045909338671891848736169640840733789245658603782695180401851371266048,8265),
    (2344,2576635941311424702504537806740956142727069971910864087032067450428104687468544,8269),
    (2345,3213509741583590270846958941971457156884627282116119479712673084233796817174528,8273),
    (2346,2171395570153162367604831136459294443470549273665386626585619895515409592000512,8277),
    (2347,3097743865298520813609810475217276215895607848929084791209137798846523365236736,8281),
    (2348,2171424212408926533793768440144895858793338556387819996654157034230806456623104,8285),
    (2349,2171439341037126031839707949663790352275784989551979911323568954052803256401920,8289),
    (2350,3097785400023111913167940581382570661302233796458568733979579068271439469699072,8293),
    (2351,2171466989453122385889269004289642175903842885626116520913594464479806992293888,8297),
    (2352,2171479881912135527231147388732587723135095254357218448329375073505842337103872,8301)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2353 (n : ℕ) (hl : 2353 ≤ n) (hu : n < 2365) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2353 12 [
    (2353,2576764272413386109655944702375153290845130067352478855718508391855146302193664,8305),
    (2354,2171509518019403251730541579473478754564716264552452514072003415797562031054848,8309),
    (2355,2171523031645282925166082966142022317161258817873388478638873549126520909053952,8313),
    (2356,2576805931366189554324456787303759897882690710963996544393375389708135080935424,8317),
    (2357,2171550680047740061486410732749333483449338233020111604164179482944059998535680,8321),
    (2358,2171564939060954855762164601519019362075989369293959645335088611919639794884608,8325),
    (2359,3097913482662412170243804455322295694243594629488043871063788498211128014602240,8329),
    (2360,3734786786018624946732618823081595652897718579221781241841418522085973180678144,8333),
    (2361,3734800299650033515974296661573735976455160095382163089291535754606767486566400,8337),
    (2362,2576891733893385874269646509346423500013288178002252417350659425602783362072576,8341),
    (2363,3734828693436011493486225367695939650606513779343840085550663298961455813222400,8345),
    (2364,3734843449368075172377253559910013236021970799485789153499948389155897669607424,8349)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2365 (n : ℕ) (hl : 2365 ≤ n) (hu : n < 2377) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2365 12 [
    (2365,3097998664033174463465933033290395782185990829193580314714705796185198113619968,8353),
    (2366,3734872091630757042967292978668368081898412002908290329422316099586475210039296,8357),
    (2367,3734886226400416804270181218559656062430234162038183147679538574822662069501952,8361),
    (2368,2576976045648752085741498310618881195101627401423907012681278324771563326275584,8365),
    (2369,3734914371738661654906337534408327693012061925696807439353740109584107051483136,8369),
    (2370,2692798833759590617354948178424974936275226913550173334017659784588907919572992,8373),
    (2371,2577018077290803268347938336900243234567163318110868546363213840161384524881920,8377),
    (2372,3734957397229172209128881732447072051589248127983434768842434106413872310599680,8381),
    (2373,3734971780481950040184870244320241232654886261546202895783380162208049748164608,8385),
    (2374,2577061227022532234666994565812613540885532892695460133527125960430008608063488,8389),
    (2375,3734999553112441806790703408255142007960452482546736983639256303314720715653120,8393),
    (2376,3735012942505557665922947553949719602709769972498537900528125521419850404765696,8397)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2377 (n : ℕ) (hl : 2377 ≤ n) (hu : n < 2389) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2377 12 [
    (2377,2577102637507352967176346856568248489419880382648535774501413465702870281183232,8401),
    (2378,3735041460522999507975056390639356774122785121919947441468525016583594003505152,8405),
    (2379,3735055222608644240716668974248868842290448076649798826650619500193585799716864,8409),
    (2380,2577145538772754601281882513203713498882213655595368807472380314123448391655424,8413),
    (2381,3735083492178619524008618714429185231903806710261058560703794122165366553591808,8417),
    (2382,3735097875418035854632645241203294113532280242996977108318845278553265341415424,8421),
    (2383,2577188315806633132344996435869301887038730715710022465970058865342649417392128,8425),
    (2384,3735126144975949586099978127273740355697913003904481962527387617024580351180800,8429),
    (2385,3735141397838834842542554666035049346732906257658418233152112605542277318574080,8433),
    (2386,2577230347451935830737376338018478954672645369932745230505162440971763355353088,8437),
    (2387,3735169170477810835215667381036628789105916915361822047227989291051528084955136,8441),
    (2388,3735182435637837072482054847833035627494038816604623227559901592451696529637376,8445)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2389 (n : ℕ) (hl : 2389 ≤ n) (hu : n < 2401) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2389 12 [
    (2389,2577273248719170555362262151755966011470724875888519726514138179209238017867776,8449),
    (2390,3735210208266614223953530844035802852304318062800672780458086512842607427616768,8453),
    (2391,3735224964210295168296679158228579393335027907568788898783982899287139618717696,8457),
    (2392,2577314410746296271304103175925217742954621867486005411577750302007066556923904,8461),
    (2393,3735254476086484077584004116771471435346299024876163825505831460326216844058624,8465),
    (2394,3214198991576378154421577320922725039978896979744345706199214694276171139489792,8469),
    (2395,2287880235786068390820416995462201194352824578837285003706398232095068894765056,8473),
    (2396,3214228379220629299657826047973269577277860215334725605054235427961608664842240,8477),
    (2397,3214241147458170086665258078452163882488085927409980866509999334614792786927616,8481),
    (2398,2287923012821720776550359634345963541878961832363857273769048469171961006718976,8485),
    (2399,1651077330388898037790189141211462574599237006663511660602277530349677977665536,8489),
    (2400,2172155121349818303221313995266245437242874901808053593075947183484447603769344,8493)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2401 (n : ℕ) (hl : 2401 ≤ n) (hu : n < 2413) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2401 12 [
    (2401,2287965292929595769830292443661832118592050456554312907564219220746886041206784,8497),
    (2402,2172183266682889685132968478812248504042490431213599238740659188473701562376192,8501),
    (2403,2172198146856497589552943883192150956103801585497796283231147243001590988619776,8505),
    (2404,2288008069965662824386235660179618841039589350949791082725143226351739719671808,8509),
    (2405,3735420366501760039884093910210603001976094721665770304307571458524785150550016,8513),
    (2406,3735433755893042806467130716644881837914103425590064107774591790831486930649088,8517),
    (2407,2288051095462320984608667757813107263430721987965886567536643429930339031408640,8521),
    (2408,3735462025458111193181660327314579499786615382682165871171479154053517886390272,8525),
    (2409,3735475414847560866933803970196909236065399314745892873290862070432558630633472,8529),
    (2410,2288093624001493805096767009803922952885878337781542800058760795283365879242752,8533),
    (2411,3735504181331300425182196415557930528746499778273901173675035320244864715087872,8537),
    (2412,2693388891813264778612884217942115124391412794834958238298847607265065643597824,8541)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2413 (n : ℕ) (hl : 2413 ≤ n) (hu : n < 2425) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2413 12 [
    (2413,2288134413342504825011271233722836772031332724365357424884955432983879138164736,8545),
    (2414,2693418776390229833650273649860662366595811813273223006881938985834124986343424,8549),
    (2415,2693432165781334886565773897278711765348388793686363011164728706124360807481344,8553),
    (2416,2288177066143501070193158183830777350655092837863691225672222615344211718660096,8557),
    (2417,2693461180728002166712736289977178801468399832474185899035223013363643224375296,8561),
    (2418,3214539220153653625613137636568184833824672606175571700694551811588007596834816,8565),
    (2419,2288220340104771949432023363900513812148531603525135513643039985958718353907712,8569),
    (2420,2693502839672232530579500175089172364326805268001228028341575617648507038482432,8573),
    (2421,2693516974452535420109339947282228561057292847823908804960809824771414715187200,8577),
    (2422,2288262123280406937666231209393872683989263621245123805215316914699736184995840,8581),
    (2423,3214610266738794758949652136594999210945302894542514403225602962988680828223488,8585),
    (2424,3214624525750117221171972926055842203294422471210994419887020744982380595855360,8589)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2425 (n : ℕ) (hl : 2425 ≤ n) (hu : n < 2437) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2425 12 [
    (2425,2288305397242003627561482903065808309044924594457505314096622454925956785840128,8593),
    (2426,3214651552995758574064243864477564217000610065205691696682868593962222674337792,8597),
    (2427,2693601161981078094354108748795132909928831271032561322378156583902387946684416,8601),
    (2428,3851539763972661027401846023090378920778980541356794097755196096397313776959488,8605),
    (2429,2172566520731577978080322500749509164163749533999296466987246096530417327669248,8609),
    (2430,2693644932869859799210254251652419229131514945422682624472901914235362288885760,8613),
    (2431,3851583410616498892833791781470352105463139675912107227161685219702301492576256,8617),
    (2432,2693671960103469217542719350105909643875354563764164823544568197291838571757568,8621),
    (2433,2172621444844170712243339204826846945083168687068763618821467960892683533172736,8625),
    (2434,3851625566486703180279013417957039555238338401671442260432386134739029691572224,8629),
    (2435,3214779138710414480424144296604046805336953007801093904102327733924002418532352,8633),
    (2436,1651601062628134974401169538586542388521662001541549468928379610935000945573888,8637)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2437 (n : ℕ) (hl : 2437 ≤ n) (hu : n < 2449) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2437 12 [
    (2437,3851668095066108593226697021704316239516521368598131760548087079397866126671872,8641),
    (2438,1651628835262204066590935258319238844330783450118109183130976409688361234776064,8645),
    (2439,1651642473111181852483007020212019314518855669923407796676652420632355382108160,8649),
    (2440,3851710002475129393308301087626777575132647238270020666374308214681628737855488,8653),
    (2441,1651670494208000951190941894757649543935887045740363539119061660929243287969792,8657),
    (2442,1651684256292197638646290311279687726354713265581519629865189126969800853504000,8661),
    (2443,3330688377939340809704603734673707442084728708048482519686640259657271498752000,8665),
    (2444,1651713271245545670883341176541349597674127886968584896787272139716421917548544,8669),
    (2445,3214921107647962557056087382086149625626903811621964907386685966726226577408000,8673),
    (2446,3330730658039235103901102411550888794379162898882487732415378074967097871867904,8677),
    (2447,3214949252957888258987769338952177992898599638031361065557571769907015259430912,8681),
    (2448,3214963263494576874435934375674143557358301993542228689234643943666897212497920,8685)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2449 (n : ℕ) (hl : 2449 ≤ n) (hu : n < 2461) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2449 12 [
    (2449,2809709281964541151669562301041976838788925508447173463404101751707408777863168,8689),
    (2450,3214991284591662545692686158114138988579256904121028015234238718058742839017472,8693),
    (2451,3736068827089506992567508310782549845115237194547949838203012292049243143241728,8697),
    (2452,2809750071290564913200287448676362001307425543070156426327196219682760799879168,8701),
    (2453,3215032695086326690762964606383563540568610415698201810304891296144928902053888,8705),
    (2454,3215047202550407654717998779931890205762678675254186332493499193029456397615104,8709),
    (2455,2809793717948001231077830095339998522000050019155442874413422042635143243358208,8713),
    (2456,2694011194778957785477446001285844030145946387421308138474892043783746269249536,8717),
    (2457,2694026447631733058847198970935198011774911284996894547375734611276492498968576,8721),
    (2458,2809835376900686200207561856964062438022766563502189773438346264059845764341760,8725),
    (2459,2694054965652604129308430394427914334613256446610499663971710894378484029071360,8729),
    (2460,2694067609650315308629057967312281436791329916591934402116036057791108661706752,8733)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2461 (n : ℕ) (hl : 2461 ≤ n) (hu : n < 2473) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2461 12 [
    (2461,2809877160063315119709035722821194820927766718164092774883116828872394154262528,8737),
    (2462,2694095879208317895511141488285207346614828348548474491345074408136820811399168,8741),
    (2463,3215175782100368759065623584733374362385339215432694779089072673572123754659840,8745),
    (2464,2288853354602700138304025806961367160347961345716227140885144671511768908873728,8749),
    (2465,3215206412058939288101310167003859088541017617690022430613024138988645583364096,8753),
    (2466,2694153784868302843457269390810978798433415819315999442883805288237128435130368,8757),
    (2467,2288895510474322850367726831566657651362609220538278459963282613709319910719488,8761),
    (2468,2694181433286431771034138324702396156081401212124144066940908727229292594429952,8765),
    (2469,2694195443836600366137705805011095065919895489318419055721384070094701858783232,8769),
    (2470,2288937293660245533996639677215421633445322456856229457568475570080309704130560,8773),
    (2471,3736352764984684875740659181645648553730506321895396864547779538855880093327360,8777),
    (2472,2694241947811584215240541738402391977256335787041198878807245568115272623759360,8781)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2473 (n : ℕ) (hl : 2473 ≤ n) (hu : n < 2485) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2473 12 [
    (2473,2288979449531927484203219028361153717403558212988341419919867614485748273782784,8785),
    (2474,3736395790479865373772950306496068050233314620492347620515976348762511445164032,8789),
    (2475,3736408186023370007435162208294910909437793389477966482628748608976392366129152,8793),
    (2476,2289021481178944799563655118209957458293284487779231113956602125661456376668160,8797),
    (2477,3736437697898907298265011016565126497898096380561069012827478389406488624168960,8801),
    (2478,3736450714589028873591059167741336898786248483882383890505650784034485707644928,8805),
    (2479,2289065376292450376203618689179565279553723323619567117117682772761884970893312,8809),
    (2480,2694353907954696747540858213566779305910473593965556078698788432481165030858752,8813),
    (2481,3736498336654075560534251455902315478245328120551125819598060166658509647446016,8817),
    (2482,2289106662544151867694464813890988718785001897973866555372697739668902130335744,8821),
    (2483,3215460589642250106573336371306455723824530148736048381348465902622727677468672,8825),
    (2484,3736539747142414378932642941880872567574585653843638781589650043954897674510336,8829)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2485 (n : ℕ) (hl : 2485 ≤ n) (hu : n < 2497) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2485 12 [
    (2485,2289150060740493555052750719000950211810129218000932458494206262367946980229120,8833),
    (2486,3736568637864239311658141595980005654138862912874583454751108887754825284329472,8837),
    (2487,3736578548775274437359853347746263598660741451548595007926733020916908508897280,8841),
    (2488,3852385297082676809551083863095414462779866705508936266551794369925941452480512,8845),
    (2489,3736607191021165570587640583213871708668553473993626442488834244352497256792064,8849),
    (2490,3736620083491795981857213290698323005193181306385611908538962704843700919812096,8853),
    (2491,2810299022518226146183397485284318546971618291381977130497220109068544665993216,8857),
    (2492,3736650216526278338984046567773081950464068578260106011801247213081305014108160,8861),
    (2493,3736667581311691495759614273374967353769567114925020433085139259073410701189120,8865),
    (2494,2810344974345195743020037896250308628184450583280525384182488493416323906412544,8869),
    (2495,3736696099347934877470667236277393306414933829406069779774126127929131509620736,8873),
    (2496,3736708743343753725761029376512513844351833275693313957046578335710358071541760,8877)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 42000 in
lemma bit2497 (n : ℕ) (hl : 2497 ≤ n) (hu : n < 2501) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  exact later 2497 4 [
    (2497,2810386633298147284254481019733246712438306094768235423622679699778897175224320,8881),
    (2498,3736734155583942211244102552479615392155718590790831821147421847344371542728704,8885),
    (2499,3736751396148090348816951495321642488784836963009627138398423754162685592076288,8889),
    (2500,1768296190083365770226747290330903946008351718533710445559900783391691540037632,8893)]
    (by decide +kernel) (by decide +kernel) n hl hu

set_option maxHeartbeats 12000000 in
lemma following (n : ℕ) (hn : 300 < n) (ha : n ≤ 2500) :
    ∃ v, IsTriangular v ∧ (Nat.digits 10 v : Multiset ℕ) = targetDigits n := by
  by_cases h1405 : n < 1405
  · by_cases h853 : n < 853
    · by_cases h577 : n < 577
      · by_cases h433 : n < 433
        · by_cases h361 : n < 361
          · by_cases h325 : n < 325
            · by_cases h313 : n < 313
              · exact bit301 n (by omega) (by omega)
              · exact bit313 n (by omega) (by omega)
            · by_cases h337 : n < 337
              · exact bit325 n (by omega) (by omega)
              · by_cases h349 : n < 349
                · exact bit337 n (by omega) (by omega)
                · exact bit349 n (by omega) (by omega)
          · by_cases h397 : n < 397
            · by_cases h373 : n < 373
              · exact bit361 n (by omega) (by omega)
              · by_cases h385 : n < 385
                · exact bit373 n (by omega) (by omega)
                · exact bit385 n (by omega) (by omega)
            · by_cases h409 : n < 409
              · exact bit397 n (by omega) (by omega)
              · by_cases h421 : n < 421
                · exact bit409 n (by omega) (by omega)
                · exact bit421 n (by omega) (by omega)
        · by_cases h505 : n < 505
          · by_cases h469 : n < 469
            · by_cases h445 : n < 445
              · exact bit433 n (by omega) (by omega)
              · by_cases h457 : n < 457
                · exact bit445 n (by omega) (by omega)
                · exact bit457 n (by omega) (by omega)
            · by_cases h481 : n < 481
              · exact bit469 n (by omega) (by omega)
              · by_cases h493 : n < 493
                · exact bit481 n (by omega) (by omega)
                · exact bit493 n (by omega) (by omega)
          · by_cases h541 : n < 541
            · by_cases h517 : n < 517
              · exact bit505 n (by omega) (by omega)
              · by_cases h529 : n < 529
                · exact bit517 n (by omega) (by omega)
                · exact bit529 n (by omega) (by omega)
            · by_cases h553 : n < 553
              · exact bit541 n (by omega) (by omega)
              · by_cases h565 : n < 565
                · exact bit553 n (by omega) (by omega)
                · exact bit565 n (by omega) (by omega)
      · by_cases h709 : n < 709
        · by_cases h637 : n < 637
          · by_cases h601 : n < 601
            · by_cases h589 : n < 589
              · exact bit577 n (by omega) (by omega)
              · exact bit589 n (by omega) (by omega)
            · by_cases h613 : n < 613
              · exact bit601 n (by omega) (by omega)
              · by_cases h625 : n < 625
                · exact bit613 n (by omega) (by omega)
                · exact bit625 n (by omega) (by omega)
          · by_cases h673 : n < 673
            · by_cases h649 : n < 649
              · exact bit637 n (by omega) (by omega)
              · by_cases h661 : n < 661
                · exact bit649 n (by omega) (by omega)
                · exact bit661 n (by omega) (by omega)
            · by_cases h685 : n < 685
              · exact bit673 n (by omega) (by omega)
              · by_cases h697 : n < 697
                · exact bit685 n (by omega) (by omega)
                · exact bit697 n (by omega) (by omega)
        · by_cases h781 : n < 781
          · by_cases h745 : n < 745
            · by_cases h721 : n < 721
              · exact bit709 n (by omega) (by omega)
              · by_cases h733 : n < 733
                · exact bit721 n (by omega) (by omega)
                · exact bit733 n (by omega) (by omega)
            · by_cases h757 : n < 757
              · exact bit745 n (by omega) (by omega)
              · by_cases h769 : n < 769
                · exact bit757 n (by omega) (by omega)
                · exact bit769 n (by omega) (by omega)
          · by_cases h817 : n < 817
            · by_cases h793 : n < 793
              · exact bit781 n (by omega) (by omega)
              · by_cases h805 : n < 805
                · exact bit793 n (by omega) (by omega)
                · exact bit805 n (by omega) (by omega)
            · by_cases h829 : n < 829
              · exact bit817 n (by omega) (by omega)
              · by_cases h841 : n < 841
                · exact bit829 n (by omega) (by omega)
                · exact bit841 n (by omega) (by omega)
    · by_cases h1129 : n < 1129
      · by_cases h985 : n < 985
        · by_cases h913 : n < 913
          · by_cases h877 : n < 877
            · by_cases h865 : n < 865
              · exact bit853 n (by omega) (by omega)
              · exact bit865 n (by omega) (by omega)
            · by_cases h889 : n < 889
              · exact bit877 n (by omega) (by omega)
              · by_cases h901 : n < 901
                · exact bit889 n (by omega) (by omega)
                · exact bit901 n (by omega) (by omega)
          · by_cases h949 : n < 949
            · by_cases h925 : n < 925
              · exact bit913 n (by omega) (by omega)
              · by_cases h937 : n < 937
                · exact bit925 n (by omega) (by omega)
                · exact bit937 n (by omega) (by omega)
            · by_cases h961 : n < 961
              · exact bit949 n (by omega) (by omega)
              · by_cases h973 : n < 973
                · exact bit961 n (by omega) (by omega)
                · exact bit973 n (by omega) (by omega)
        · by_cases h1057 : n < 1057
          · by_cases h1021 : n < 1021
            · by_cases h997 : n < 997
              · exact bit985 n (by omega) (by omega)
              · by_cases h1009 : n < 1009
                · exact bit997 n (by omega) (by omega)
                · exact bit1009 n (by omega) (by omega)
            · by_cases h1033 : n < 1033
              · exact bit1021 n (by omega) (by omega)
              · by_cases h1045 : n < 1045
                · exact bit1033 n (by omega) (by omega)
                · exact bit1045 n (by omega) (by omega)
          · by_cases h1093 : n < 1093
            · by_cases h1069 : n < 1069
              · exact bit1057 n (by omega) (by omega)
              · by_cases h1081 : n < 1081
                · exact bit1069 n (by omega) (by omega)
                · exact bit1081 n (by omega) (by omega)
            · by_cases h1105 : n < 1105
              · exact bit1093 n (by omega) (by omega)
              · by_cases h1117 : n < 1117
                · exact bit1105 n (by omega) (by omega)
                · exact bit1117 n (by omega) (by omega)
      · by_cases h1261 : n < 1261
        · by_cases h1189 : n < 1189
          · by_cases h1153 : n < 1153
            · by_cases h1141 : n < 1141
              · exact bit1129 n (by omega) (by omega)
              · exact bit1141 n (by omega) (by omega)
            · by_cases h1165 : n < 1165
              · exact bit1153 n (by omega) (by omega)
              · by_cases h1177 : n < 1177
                · exact bit1165 n (by omega) (by omega)
                · exact bit1177 n (by omega) (by omega)
          · by_cases h1225 : n < 1225
            · by_cases h1201 : n < 1201
              · exact bit1189 n (by omega) (by omega)
              · by_cases h1213 : n < 1213
                · exact bit1201 n (by omega) (by omega)
                · exact bit1213 n (by omega) (by omega)
            · by_cases h1237 : n < 1237
              · exact bit1225 n (by omega) (by omega)
              · by_cases h1249 : n < 1249
                · exact bit1237 n (by omega) (by omega)
                · exact bit1249 n (by omega) (by omega)
        · by_cases h1333 : n < 1333
          · by_cases h1297 : n < 1297
            · by_cases h1273 : n < 1273
              · exact bit1261 n (by omega) (by omega)
              · by_cases h1285 : n < 1285
                · exact bit1273 n (by omega) (by omega)
                · exact bit1285 n (by omega) (by omega)
            · by_cases h1309 : n < 1309
              · exact bit1297 n (by omega) (by omega)
              · by_cases h1321 : n < 1321
                · exact bit1309 n (by omega) (by omega)
                · exact bit1321 n (by omega) (by omega)
          · by_cases h1369 : n < 1369
            · by_cases h1345 : n < 1345
              · exact bit1333 n (by omega) (by omega)
              · by_cases h1357 : n < 1357
                · exact bit1345 n (by omega) (by omega)
                · exact bit1357 n (by omega) (by omega)
            · by_cases h1381 : n < 1381
              · exact bit1369 n (by omega) (by omega)
              · by_cases h1393 : n < 1393
                · exact bit1381 n (by omega) (by omega)
                · exact bit1393 n (by omega) (by omega)
  · by_cases h1957 : n < 1957
    · by_cases h1681 : n < 1681
      · by_cases h1537 : n < 1537
        · by_cases h1465 : n < 1465
          · by_cases h1429 : n < 1429
            · by_cases h1417 : n < 1417
              · exact bit1405 n (by omega) (by omega)
              · exact bit1417 n (by omega) (by omega)
            · by_cases h1441 : n < 1441
              · exact bit1429 n (by omega) (by omega)
              · by_cases h1453 : n < 1453
                · exact bit1441 n (by omega) (by omega)
                · exact bit1453 n (by omega) (by omega)
          · by_cases h1501 : n < 1501
            · by_cases h1477 : n < 1477
              · exact bit1465 n (by omega) (by omega)
              · by_cases h1489 : n < 1489
                · exact bit1477 n (by omega) (by omega)
                · exact bit1489 n (by omega) (by omega)
            · by_cases h1513 : n < 1513
              · exact bit1501 n (by omega) (by omega)
              · by_cases h1525 : n < 1525
                · exact bit1513 n (by omega) (by omega)
                · exact bit1525 n (by omega) (by omega)
        · by_cases h1609 : n < 1609
          · by_cases h1573 : n < 1573
            · by_cases h1549 : n < 1549
              · exact bit1537 n (by omega) (by omega)
              · by_cases h1561 : n < 1561
                · exact bit1549 n (by omega) (by omega)
                · exact bit1561 n (by omega) (by omega)
            · by_cases h1585 : n < 1585
              · exact bit1573 n (by omega) (by omega)
              · by_cases h1597 : n < 1597
                · exact bit1585 n (by omega) (by omega)
                · exact bit1597 n (by omega) (by omega)
          · by_cases h1645 : n < 1645
            · by_cases h1621 : n < 1621
              · exact bit1609 n (by omega) (by omega)
              · by_cases h1633 : n < 1633
                · exact bit1621 n (by omega) (by omega)
                · exact bit1633 n (by omega) (by omega)
            · by_cases h1657 : n < 1657
              · exact bit1645 n (by omega) (by omega)
              · by_cases h1669 : n < 1669
                · exact bit1657 n (by omega) (by omega)
                · exact bit1669 n (by omega) (by omega)
      · by_cases h1813 : n < 1813
        · by_cases h1741 : n < 1741
          · by_cases h1705 : n < 1705
            · by_cases h1693 : n < 1693
              · exact bit1681 n (by omega) (by omega)
              · exact bit1693 n (by omega) (by omega)
            · by_cases h1717 : n < 1717
              · exact bit1705 n (by omega) (by omega)
              · by_cases h1729 : n < 1729
                · exact bit1717 n (by omega) (by omega)
                · exact bit1729 n (by omega) (by omega)
          · by_cases h1777 : n < 1777
            · by_cases h1753 : n < 1753
              · exact bit1741 n (by omega) (by omega)
              · by_cases h1765 : n < 1765
                · exact bit1753 n (by omega) (by omega)
                · exact bit1765 n (by omega) (by omega)
            · by_cases h1789 : n < 1789
              · exact bit1777 n (by omega) (by omega)
              · by_cases h1801 : n < 1801
                · exact bit1789 n (by omega) (by omega)
                · exact bit1801 n (by omega) (by omega)
        · by_cases h1885 : n < 1885
          · by_cases h1849 : n < 1849
            · by_cases h1825 : n < 1825
              · exact bit1813 n (by omega) (by omega)
              · by_cases h1837 : n < 1837
                · exact bit1825 n (by omega) (by omega)
                · exact bit1837 n (by omega) (by omega)
            · by_cases h1861 : n < 1861
              · exact bit1849 n (by omega) (by omega)
              · by_cases h1873 : n < 1873
                · exact bit1861 n (by omega) (by omega)
                · exact bit1873 n (by omega) (by omega)
          · by_cases h1921 : n < 1921
            · by_cases h1897 : n < 1897
              · exact bit1885 n (by omega) (by omega)
              · by_cases h1909 : n < 1909
                · exact bit1897 n (by omega) (by omega)
                · exact bit1909 n (by omega) (by omega)
            · by_cases h1933 : n < 1933
              · exact bit1921 n (by omega) (by omega)
              · by_cases h1945 : n < 1945
                · exact bit1933 n (by omega) (by omega)
                · exact bit1945 n (by omega) (by omega)
    · by_cases h2233 : n < 2233
      · by_cases h2089 : n < 2089
        · by_cases h2017 : n < 2017
          · by_cases h1981 : n < 1981
            · by_cases h1969 : n < 1969
              · exact bit1957 n (by omega) (by omega)
              · exact bit1969 n (by omega) (by omega)
            · by_cases h1993 : n < 1993
              · exact bit1981 n (by omega) (by omega)
              · by_cases h2005 : n < 2005
                · exact bit1993 n (by omega) (by omega)
                · exact bit2005 n (by omega) (by omega)
          · by_cases h2053 : n < 2053
            · by_cases h2029 : n < 2029
              · exact bit2017 n (by omega) (by omega)
              · by_cases h2041 : n < 2041
                · exact bit2029 n (by omega) (by omega)
                · exact bit2041 n (by omega) (by omega)
            · by_cases h2065 : n < 2065
              · exact bit2053 n (by omega) (by omega)
              · by_cases h2077 : n < 2077
                · exact bit2065 n (by omega) (by omega)
                · exact bit2077 n (by omega) (by omega)
        · by_cases h2161 : n < 2161
          · by_cases h2125 : n < 2125
            · by_cases h2101 : n < 2101
              · exact bit2089 n (by omega) (by omega)
              · by_cases h2113 : n < 2113
                · exact bit2101 n (by omega) (by omega)
                · exact bit2113 n (by omega) (by omega)
            · by_cases h2137 : n < 2137
              · exact bit2125 n (by omega) (by omega)
              · by_cases h2149 : n < 2149
                · exact bit2137 n (by omega) (by omega)
                · exact bit2149 n (by omega) (by omega)
          · by_cases h2197 : n < 2197
            · by_cases h2173 : n < 2173
              · exact bit2161 n (by omega) (by omega)
              · by_cases h2185 : n < 2185
                · exact bit2173 n (by omega) (by omega)
                · exact bit2185 n (by omega) (by omega)
            · by_cases h2209 : n < 2209
              · exact bit2197 n (by omega) (by omega)
              · by_cases h2221 : n < 2221
                · exact bit2209 n (by omega) (by omega)
                · exact bit2221 n (by omega) (by omega)
      · by_cases h2365 : n < 2365
        · by_cases h2293 : n < 2293
          · by_cases h2257 : n < 2257
            · by_cases h2245 : n < 2245
              · exact bit2233 n (by omega) (by omega)
              · exact bit2245 n (by omega) (by omega)
            · by_cases h2269 : n < 2269
              · exact bit2257 n (by omega) (by omega)
              · by_cases h2281 : n < 2281
                · exact bit2269 n (by omega) (by omega)
                · exact bit2281 n (by omega) (by omega)
          · by_cases h2329 : n < 2329
            · by_cases h2305 : n < 2305
              · exact bit2293 n (by omega) (by omega)
              · by_cases h2317 : n < 2317
                · exact bit2305 n (by omega) (by omega)
                · exact bit2317 n (by omega) (by omega)
            · by_cases h2341 : n < 2341
              · exact bit2329 n (by omega) (by omega)
              · by_cases h2353 : n < 2353
                · exact bit2341 n (by omega) (by omega)
                · exact bit2353 n (by omega) (by omega)
        · by_cases h2437 : n < 2437
          · by_cases h2401 : n < 2401
            · by_cases h2377 : n < 2377
              · exact bit2365 n (by omega) (by omega)
              · by_cases h2389 : n < 2389
                · exact bit2377 n (by omega) (by omega)
                · exact bit2389 n (by omega) (by omega)
            · by_cases h2413 : n < 2413
              · exact bit2401 n (by omega) (by omega)
              · by_cases h2425 : n < 2425
                · exact bit2413 n (by omega) (by omega)
                · exact bit2425 n (by omega) (by omega)
          · by_cases h2473 : n < 2473
            · by_cases h2449 : n < 2449
              · exact bit2437 n (by omega) (by omega)
              · by_cases h2461 : n < 2461
                · exact bit2449 n (by omega) (by omega)
                · exact bit2461 n (by omega) (by omega)
            · by_cases h2485 : n < 2485
              · exact bit2473 n (by omega) (by omega)
              · by_cases h2497 : n < 2497
                · exact bit2485 n (by omega) (by omega)
                · exact bit2497 n (by omega) (by omega)

end DigitCone

/- The first two steps concern the remaining four-digit inputs and
   the five-digit inputs respectively. The last two are split by
   the lattice type of the first digit moment, as in lowerTail.
   The right sides compute the target in at most fifteen columns. -/
def H1 : Prop :=
  ∀ n : ℕ, 2500 < n → n < 10000 →
    ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 →
      (Nat.digits 10 v).count d =
        let e := if d=0 then 10 else d
        ∑ j ∈ Finset.range (Nat.digits 10 n).length,
          let w := 10^j
          let q := (n+1)/w
          let r := (n+1)%w
          (w-r)*((q+9-e)/10) + r*((q+10-e)/10)

def H2 : Prop :=
  ∀ n : ℕ, 10000 ≤ n → n < 100000 →
    ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 →
      (Nat.digits 10 v).count d =
        let e := if d=0 then 10 else d
        ∑ j ∈ Finset.range (Nat.digits 10 n).length,
          let w := 10^j
          let q := (n+1)/w
          let r := (n+1)%w
          (w-r)*((q+9-e)/10) + r*((q+10-e)/10)

def H3 : Prop :=
  ∀ n : ℕ, 100000 ≤ n → n < 10^15 → n%3 ≠ 1 →
    ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 →
      (Nat.digits 10 v).count d =
        let e := if d=0 then 10 else d
        ∑ j ∈ Finset.range (Nat.digits 10 n).length,
          let w := 10^j
          let q := (n+1)/w
          let r := (n+1)%w
          (w-r)*((q+9-e)/10) + r*((q+10-e)/10)

def H4 : Prop :=
  ∀ n : ℕ, 100000 ≤ n → n < 10^15 → n%3 = 1 →
    ∃ v : ℕ, IsTriangular v ∧ ∀ d : ℕ, d < 10 →
      (Nat.digits 10 v).count d =
        let e := if d=0 then 10 else d
        ∑ j ∈ Finset.range (Nat.digits 10 n).length,
          let w := 10^j
          let q := (n+1)/w
          let r := (n+1)%w
          (w-r)*((q+9-e)/10) + r*((q+10-e)/10)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a069601.main := by
  intro h₁ h₂ h₃ h₄ n hn he
  by_cases ht : 10^15 ≤ n
  · exact DigitCone.lowerTail n ht
  by_cases hp : n ≤ 2500
  · by_cases h : n ≤ 300
    · obtain ⟨v,hv,hd⟩ := DigitCone.first n hn he h
      exact DigitCone.atMinimum n v hv hd
    · obtain ⟨v,hv,hd⟩ := DigitCone.following n (by omega) hp
      exact DigitCone.atMinimum n v hv hd
  by_cases hs : n < 10000
  · obtain ⟨v,hv,hd⟩ := h₁ n (by omega) hs
    refine DigitCone.atMinimum n v hv (DigitCone.eq_of_counts n v ?_)
    intro d h
    rw [hd d h,DigitCone.inventory n d h]
  by_cases hr : n < 100000
  · obtain ⟨v,hv,hd⟩ := h₂ n (by omega) hr
    refine DigitCone.atMinimum n v hv (DigitCone.eq_of_counts n v ?_)
    intro d h
    rw [hd d h,DigitCone.inventory n d h]
  by_cases hm : n%3 = 1
  · obtain ⟨v,hv,hd⟩ := h₄ n (by omega) (by omega) hm
    refine DigitCone.atMinimum n v hv (DigitCone.eq_of_counts n v ?_)
    intro d h
    rw [hd d h,DigitCone.inventory n d h]
  · obtain ⟨v,hv,hd⟩ := h₃ n (by omega) (by omega) hm
    refine DigitCone.atMinimum n v hv (DigitCone.eq_of_counts n v ?_)
    intro d h
    rw [hd d h,DigitCone.inventory n d h]

end OMA.R_oeis_a069601_R1
