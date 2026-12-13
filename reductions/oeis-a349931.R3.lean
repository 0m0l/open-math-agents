import OMAStatements.S_oeis_a349931
import Mathlib

/-!
A349931 and Wilf's complementary Bell conjecture. The ordered bridge
is proved here, rather than assumed: split/merge at the first
p-divisible factor. Repeated primes have no fixed lists. For squarefree
n, fixed lists are exactly the ordered factorizations of n/p with an
appended p; the parity of the total count survives induction down to 1.
The marked-factor bijection also proves the unordered partition correspondence.
Only four residue-restricted complementary Bell nonvanishing hypotheses remain.
Source: OEIS A349931; De Wannemacker--Laffey--Osburn (arXiv:math/0608085).
Project notes #757972, #872604 and #1031048 describe the earlier
parity and modulo-3/8 routes. This submission adds the modulo-5
window and proves the bridges within the same reduction.
-/

namespace OMA.R_oeis_a349931_R3

private theorem factor_bound (l : List ℕ) (hl : ∀ a ∈ l, 2 ≤ a) :
    1 ≤ l.prod ∧ l.length ≤ l.prod ∧ ∀ a ∈ l, a ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a (by simp)
    obtain ⟨hp,hlen,hmem⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    have ht : 2 * t.prod ≤ a * t.prod := Nat.mul_le_mul_right _ ha
    have hh : a * 1 ≤ a * t.prod := Nat.mul_le_mul_left _ hp
    simp only [List.prod_cons, List.length_cons]
    refine ⟨by omega,by omega,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · simpa using hh
    · have h := hmem z hz
      omega

private theorem factor_finite (n : ℕ) :
    {l : List ℕ | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n}.Finite := by
  let g : List (Fin (n+1)) → List ℕ := List.map Fin.val
  refine ((List.finite_length_le (Fin (n+1)) n).image g).subset ?_
  rintro l ⟨hl,hn⟩
  obtain ⟨_,hh,hm⟩ := factor_bound l hl
  let u := l.attach.map fun x => (⟨x.val, by
    have h := hm x.val x.property
    omega⟩ : Fin (n+1))
  refine ⟨u, ?_, ?_⟩
  · simpa [u, hn] using hh
  · simp [g, u, List.map_map, Function.comp_def, List.attach_map_subtype_val]

private theorem factor_count_step (n p m : ℕ) (hp : p.Prime)
    (hnm : n = p*m) (hnp : ¬ p ∣ m) :
    {l : List ℕ | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n}.ncard % 2 =
      {l : List ℕ | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = m}.ncard % 2 := by
  let f : List ℕ → List ℕ :=
    List.rec (motive := fun _ => List ℕ) [] (fun a l g =>
      if p ∣ a then
        if a = p then
          match l with
          | [] => [a]
          | t :: ts => (p*t) :: ts
        else p :: (a / p) :: l
      else a :: g)
  have fcons (a : ℕ) (l : List ℕ) :
      f (a :: l) =
        if p ∣ a then
          if a = p then
            match l with
            | [] => [a]
            | t :: ts => (p*t) :: ts
          else p :: (a / p) :: l
        else a :: f l := rfl
  have hp0 := hp.pos
  have hp2 := hp.two_le
  have div_mul (v : ℕ) : (p*v)/p = v := by
    rw [mul_comm]
    exact Nat.mul_div_cancel _ hp0
  have pne (v : ℕ) (hv : 2 ≤ v) : p * v ≠ p := by
    intro he
    have hh := Nat.mul_le_mul_left p hv
    omega
  let terminal : List ℕ → Prop := fun l => ∃ u : List ℕ, l = u ++ [p] ∧ ¬ p ∣ u.prod
  have terminal_cons (a : ℕ) (l : List ℕ) :
      terminal (a :: l) ↔ (a = p ∧ l = []) ∨ (¬p ∣ a ∧ terminal l) := by
    constructor
    · rintro ⟨u,hu,hpnu⟩
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hu
        exact Or.inl hu
      | cons b u =>
        simp only [List.cons_append, List.cons.injEq] at hu
        rcases hu with ⟨hab,he⟩
        subst b
        rw [List.prod_cons, hp.dvd_mul] at hpnu
        exact Or.inr ⟨fun h => hpnu (Or.inl h), ⟨u,he,fun h => hpnu (Or.inr h)⟩⟩
    · rintro (⟨rfl,rfl⟩ | ⟨ha,u,rfl,hu⟩)
      · exact ⟨[],rfl, fun h => hp.one_lt.ne' (Nat.dvd_one.mp h)⟩
      · exact ⟨a :: u,rfl,by rw [List.prod_cons, hp.dvd_mul]; exact fun h => h.elim ha hu⟩
  have fact : ∀ l : List ℕ, (∀ z ∈ l, 2 ≤ z) → p ∣ l.prod →
      (∀ z ∈ f l, 2 ≤ z) ∧ (f l).prod = l.prod ∧ f (f l) = l ∧
        (f l = l ↔ terminal l) ∧
        (f l ≠ l → (f l).length % 2 = (l.length + 1) % 2) := by
    intro l
    induction l with
    | nil =>
      intro _ hn
      exact False.elim (hp.one_lt.ne' (Nat.dvd_one.mp hn))
    | cons a l ih =>
      intro hs hn
      have ha2 := hs a (by simp)
      have htail : ∀ z ∈ l, 2 ≤ z := fun z hz => hs z (List.mem_cons_of_mem _ hz)
      by_cases ha : p ∣ a
      · by_cases he : a = p
        · subst a
          cases l with
          | nil =>
            have hf : f [p] = [p] := (fcons p []).trans (by simp)
            rw [hf]
            exact ⟨hs, rfl, hf, ⟨fun _ => (terminal_cons p []).2 (Or.inl ⟨rfl,rfl⟩),
              fun _ => rfl⟩, fun h => (h rfl).elim⟩
          | cons t ts =>
            have ht : 2 ≤ t := htail t (by simp)
            have hdvd : p ∣ p*t := dvd_mul_right p t
            have heq : f (p :: t :: ts) = (p*t) :: ts := by
              exact (fcons p (t :: ts)).trans (by simp)
            have hinv : f ((p*t) :: ts) = p :: t :: ts := by
              rw [fcons]
              simp [hdvd, pne t ht, div_mul]
            rw [heq]
            refine ⟨?_, ?_, hinv, ?_, ?_⟩
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · have hh := Nat.mul_le_mul hp2 ht
                omega
              · exact htail z (List.mem_cons_of_mem _ hz)
            · simp [List.prod_cons, mul_assoc]
            · have hnot : ¬ terminal (p :: t :: ts) := by
                rw [terminal_cons]
                simp
              exact ⟨fun e => by
                have hlen := congrArg List.length e
                simp only [List.length_cons] at hlen
                omega,
                fun h => (hnot h).elim⟩
            · intro _
              simp only [List.length_cons]
              omega
        · obtain ⟨v,hv⟩ := ha
          have hv2 : 2 ≤ v := by
            by_contra! h
            interval_cases v <;> simp_all
          have hquot : a / p = v := by rw [hv, div_mul]
          have heq : f (a :: l) = p :: v :: l := by
            rw [fcons]
            simp [show p ∣ a from ⟨v,hv⟩, he, hquot]
          have hinv : f (p :: v :: l) = a :: l := by
            exact (fcons p (v :: l)).trans (by simp [← hv])
          rw [heq]
          refine ⟨?_, ?_, hinv, ?_, ?_⟩
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hp2
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hv2
            exact htail z hz
          · simp [List.prod_cons, hv, mul_assoc]
          · have hnot : ¬ terminal (a :: l) := by
              rw [terminal_cons]
              simp [he, show p ∣ a from ⟨v,hv⟩]
            exact ⟨fun e => by
              have hlen := congrArg List.length e
              simp only [List.length_cons] at hlen
              omega,
              fun h => (hnot h).elim⟩
          · intro _
            simp only [List.length_cons]
      · have hprod : p ∣ l.prod := (hp.dvd_mul.mp (by simpa using hn)).resolve_left ha
        obtain ⟨hg,hp',hi,hterm,hpar⟩ := ih htail hprod
        have heq : f (a :: l) = a :: f l := by rw [fcons, if_neg ha]
        have hinv : f (a :: f l) = a :: l := by rw [fcons, if_neg ha, hi]
        rw [heq]
        refine ⟨?_, ?_, hinv, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ha2
          exact hg z hz
        · simp [List.prod_cons, hp']
        · rw [terminal_cons]
          have hne : a ≠ p := fun e => ha (by rw [e] <;> exact dvd_rfl)
          simpa [hne,ha] using hterm
        · intro hn'
          have hf' : f l ≠ l := fun e => hn' (congrArg (List.cons a) e)
          have hh := hpar hf'
          simp only [List.length_cons]
          omega
  let allF : Set (List ℕ) := {l | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n}
  let rest : Set (List ℕ) := {l | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = m}
  let fix : Set (List ℕ) := {l | l ∈ allF ∧ f l = l}
  let E : Set (List ℕ) := {l | l ∈ allF ∧ f l ≠ l ∧ Even l.length}
  let O : Set (List ℕ) := {l | l ∈ allF ∧ f l ≠ l ∧ Odd l.length}
  have d_n : p ∣ n := ⟨m,hnm⟩
  have inv (l : List ℕ) (hl : l ∈ allF) :
      f l ∈ allF ∧ f (f l) = l ∧ (f l = l ↔ terminal l) ∧
        (f l ≠ l → (Even (f l).length ↔ Odd l.length) ∧
          (Odd (f l).length ↔ Even l.length)) := by
    obtain ⟨hg,hpr,hi,ht,hpa⟩ := fact l hl.1 (by simpa only [hl.2] using d_n)
    refine ⟨⟨hg,hpr.trans hl.2⟩,hi,ht,?_⟩
    intro h
    have hh := hpa h
    simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero, Nat.odd_iff]
    exact ⟨by omega,by omega⟩
  let toO (l : E) : O := ⟨f l.val, by
    obtain ⟨hf,hi,_,hpa⟩ := inv l.val l.property.1
    have hne : f (f l.val) ≠ f l.val := by rw [hi]; exact Ne.symm l.property.2.1
    exact ⟨hf,hne,((hpa l.property.2.1).2).2 l.property.2.2⟩⟩
  let toE (l : O) : E := ⟨f l.val, by
    obtain ⟨hf,hi,_,hpa⟩ := inv l.val l.property.1
    have hne : f (f l.val) ≠ f l.val := by rw [hi]; exact Ne.symm l.property.2.1
    exact ⟨hf,hne,((hpa l.property.2.1).1).2 l.property.2.2⟩⟩
  have inverseE (l : E) : toE (toO l) = l := by
    apply Subtype.ext
    change f (f l.val) = l.val
    exact (inv l.val l.property.1).2.1
  have inverseO (l : O) : toO (toE l) = l := by
    apply Subtype.ext
    change f (f l.val) = l.val
    exact (inv l.val l.property.1).2.1
  have same : E.ncard = O.ncard :=
    Set.ncard_congr' (S := E) (T := O) ⟨toO, toE, inverseE, inverseO⟩
  have fixE : fix.ncard = rest.ncard := by
    symm
    let app : List ℕ → List ℕ := fun l => l ++ [p]
    have into (l : List ℕ) (hl : l ∈ rest) : app l ∈ fix := by
      have hv : app l ∈ allF := by
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases List.mem_append.mp hz with hm | hm
          · exact hl.1 z hm
          · have e : z = p := by simpa using hm
            simpa [e] using hp2
        · change (l ++ [p]).prod = n
          simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, hl.2, hnm]
          exact mul_comm m p
      exact ⟨hv,(inv (app l) hv).2.2.1.mpr ⟨l,rfl,by simpa only [hl.2] using hnp⟩⟩
    have onto (l : List ℕ) (hl : l ∈ fix) :
        ∃ u : List ℕ, u ∈ rest ∧ app u = l := by
      obtain ⟨u,hu,_⟩ := (inv l hl.1).2.2.1.mp hl.2
      have hpr : u.prod = m := by
        have hprod := hl.1.2
        rw [hu, List.prod_append, hnm] at hprod
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
        rw [mul_comm u.prod p] at hprod
        exact Nat.eq_of_mul_eq_mul_left hp0 hprod
      exact ⟨u,⟨fun z hz => hl.1.1 z (by rw [hu]; exact List.mem_append.mpr (Or.inl hz)),hpr⟩,hu.symm⟩
    have hj : Set.BijOn app rest fix := by
      refine ⟨into, ?_, ?_⟩
      · intro a _ b _ hab
        exact List.append_cancel_right hab
      · intro l hl
        obtain ⟨u,hu,he⟩ := onto l hl
        exact ⟨u,hu,he⟩
    exact hj.ncard_eq
  have hfAll : allF.Finite := factor_finite n
  have hE : E.Finite := hfAll.subset (fun _ h => h.1)
  have hO : O.Finite := hfAll.subset (fun _ h => h.1)
  have hF : fix.Finite := hfAll.subset (fun _ h => h.1)
  have disEO : Disjoint E O := by
    refine Set.disjoint_left.mpr ?_
    intro l he ho
    exact (Nat.not_even_iff_odd.mpr ho.2.2) he.2.2
  have disFix : Disjoint (E ∪ O) fix := by
    refine Set.disjoint_left.mpr ?_
    intro l he hf
    exact he.elim (fun h => h.2.1 hf.2) (fun h => h.2.1 hf.2)
  have heq : allF = (E ∪ O) ∪ fix := by
    apply Set.ext
    intro l
    change l ∈ allF ↔ (l ∈ E ∨ l ∈ O) ∨ l ∈ fix
    constructor
    · intro hl
      rcases Classical.em (f l = l) with hx | hx
      · have hf : l ∈ fix := ⟨hl, hx⟩
        exact Or.inr hf
      · rcases Classical.em (Even l.length) with he | he
        · have hm : l ∈ E := ⟨hl, hx, he⟩
          exact Or.inl (Or.inl hm)
        · have hm : l ∈ O := ⟨hl, hx, Nat.not_even_iff_odd.mp he⟩
          exact Or.inl (Or.inr hm)
    · rintro ((h | h) | h) <;> exact h.1
  change allF.ncard % 2 = rest.ncard % 2
  have count : allF.ncard = E.ncard + O.ncard + fix.ncard := calc
    allF.ncard = ((E ∪ O) ∪ fix).ncard :=
      congrArg (fun s : Set (List ℕ) => s.ncard) heq
    _ = (E ∪ O).ncard + fix.ncard := Set.ncard_union_eq disFix (hE.union hO) hF
    _ = E.ncard + O.ncard + fix.ncard := by rw [Set.ncard_union_eq disEO hE hO]
  rw [count, same, fixE]
  omega

private theorem factor_count_odd (n : ℕ) (hn : Squarefree n) :
    {l : List ℕ | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n}.ncard % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      have hset : {l : List ℕ | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = 1} = {[]} := by
        ext l
        constructor
        · rintro ⟨hl,hpr⟩
          cases l with
          | nil => simp
          | cons a l =>
            have ha := hl a (by simp)
            have hh := (factor_bound (a :: l) hl).2.2 a (by simp)
            rw [hpr] at hh
            omega
        · intro hl
          have he : l = [] := by simpa using hl
          subst l
          simp
      simp [hset]
    · have hn0 := hn.ne_zero
      have hgt : 1 < n := by omega
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 from h1)
      obtain ⟨m,hm⟩ := hd
      have hm0 : 0 < m := by
        by_contra! h
        have h0 : m = 0 := by omega
        simp [h0] at hm
        exact hn0 hm
      have hless : m < n := by
        have h2 := Nat.mul_le_mul_right m hp.two_le
        omega
      have hnpm : ¬ p ∣ m := by
        intro h
        have hh : p*p ∣ n := by rw [hm]; exact mul_dvd_mul (dvd_refl p) h
        exact (Nat.squarefree_iff_prime_squarefree.mp hn p hp) hh
      have hsm : Squarefree m := by rw [hm] at hn; exact hn.of_mul_right
      rw [factor_count_step n p m hp hm hnpm]
      exact ih m hless hsm

private theorem ordered_not_balance_of_squarefree (n : ℕ) (hn : Squarefree n) :
    {l : List ℕ | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n ∧ Even l.length}.ncard ≠
      {l : List ℕ | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n ∧ Odd l.length}.ncard := by
  let E : Set (List ℕ) := {l | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n ∧ Even l.length}
  let O : Set (List ℕ) := {l | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n ∧ Odd l.length}
  have hf := factor_finite n
  have he : E.Finite := hf.subset (fun _ h => ⟨h.1,h.2.1⟩)
  have ho : O.Finite := hf.subset (fun _ h => ⟨h.1,h.2.1⟩)
  have hd : Disjoint E O := by
    refine Set.disjoint_left.mpr ?_
    intro l he ho
    exact (Nat.not_even_iff_odd.mpr ho.2.2) he.2.2
  have hu : {l : List ℕ | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n} = E ∪ O := by
    ext l
    constructor
    · rintro ⟨hl,hp⟩
      by_cases hl' : Even l.length
      · exact Or.inl ⟨hl,hp,hl'⟩
      · exact Or.inr ⟨hl,hp,Nat.not_even_iff_odd.mp hl'⟩
    · rintro (h | h) <;> exact ⟨h.1,h.2.1⟩
  have hpar := factor_count_odd n hn
  rw [hu, Set.ncard_union_eq hd he ho] at hpar
  change E.ncard ≠ O.ncard
  intro heq
  omega

private theorem repeated_prime_balance (n p : ℕ) (hp : p.Prime) (hd : p*p ∣ n) :
    {l : List ℕ | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n ∧ Even l.length}.ncard =
      {l : List ℕ | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n ∧ Odd l.length}.ncard := by
  let f : List ℕ → List ℕ :=
    List.rec (motive := fun _ => List ℕ) [] (fun a l g =>
      if p ∣ a then
        if a = p then
          match l with
          | [] => [a]
          | t :: ts => (p*t) :: ts
        else p :: (a / p) :: l
      else a :: g)
  have fcons (a : ℕ) (l : List ℕ) :
      f (a :: l) =
        if p ∣ a then
          if a = p then
            match l with
            | [] => [a]
            | t :: ts => (p*t) :: ts
          else p :: (a / p) :: l
        else a :: f l := rfl
  have hp0 := hp.pos
  have hp2 := hp.two_le
  have div_mul (v : ℕ) : (p*v)/p = v := by
    rw [mul_comm]
    exact Nat.mul_div_cancel _ hp0
  have pne (v : ℕ) (hv : 2 ≤ v) : p * v ≠ p := by
    intro he
    have hh := Nat.mul_le_mul_left p hv
    omega
  have fact : ∀ l : List ℕ, (∀ z ∈ l, 2 ≤ z) → p*p ∣ l.prod →
      (∀ z ∈ f l, 2 ≤ z) ∧ (f l).prod = l.prod ∧
        f (f l) = l ∧ (f l).length % 2 = (l.length + 1) % 2 := by
    intro l
    induction l with
    | nil =>
      intro _ hn
      have hh := Nat.le_of_dvd (show 0 < (1 : ℕ) by decide) hn
      have hh' := Nat.mul_le_mul hp2 hp2
      have hh'' : (2 : ℕ)*2 = 4 := rfl
      omega
    | cons a l ih =>
      intro hs hn
      have ha2 := hs a (by simp)
      have htail : ∀ z ∈ l, 2 ≤ z := fun z hz => hs z (List.mem_cons_of_mem _ hz)
      by_cases ha : p ∣ a
      · by_cases he : a = p
        · subst a
          cases l with
          | nil =>
            have hh := Nat.le_of_dvd hp0 (show p*p ∣ p by simpa using hn)
            have hh' := Nat.mul_le_mul_left p hp2
            exfalso
            omega
          | cons t ts =>
            have ht : 2 ≤ t := htail t (by simp)
            have hdvd : p ∣ p*t := dvd_mul_right p t
            have heq : f (p :: t :: ts) = (p*t) :: ts := by
              exact (fcons p (t :: ts)).trans (by simp)
            have hinv : f ((p*t) :: ts) = p :: t :: ts := by
              rw [fcons]
              simp [hdvd, pne t ht, div_mul]
            rw [heq]
            refine ⟨?_, ?_, hinv, ?_⟩
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · have hh := Nat.mul_le_mul hp2 ht
                omega
              · exact htail z (List.mem_cons_of_mem _ hz)
            · simp [List.prod_cons, mul_assoc]
            · simp only [List.length_cons]
              omega
        · obtain ⟨v,hv⟩ := ha
          have hv2 : 2 ≤ v := by
            by_contra! h
            interval_cases v <;> simp_all
          have hquot : a / p = v := by rw [hv, div_mul]
          have heq : f (a :: l) = p :: v :: l := by
            rw [fcons]
            simp [show p ∣ a from ⟨v,hv⟩, he, hquot]
          have hinv : f (p :: v :: l) = a :: l := by
            exact (fcons p (v :: l)).trans (by simp [← hv])
          rw [heq]
          refine ⟨?_, ?_, hinv, ?_⟩
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hp2
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hv2
            exact htail z hz
          · simp [List.prod_cons, hv, mul_assoc]
          · simp only [List.length_cons] <;> omega
      · have hc : Nat.Coprime (p*p) a := by
          simpa [pow_two] using (hp.coprime_iff_not_dvd.mpr ha).pow_left 2
        have hprod : p*p ∣ l.prod := hc.dvd_of_dvd_mul_left (by simpa using hn)
        obtain ⟨hg,hp',hi,hpar⟩ := ih htail hprod
        have heq : f (a :: l) = a :: f l := by rw [fcons, if_neg ha]
        have hinv : f (a :: f l) = a :: l := by rw [fcons, if_neg ha, hi]
        rw [heq]
        refine ⟨?_, ?_, hinv, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ha2
          exact hg z hz
        · simp [List.prod_cons, hp']
        · simp only [List.length_cons]
          omega
  let E : Set (List ℕ) :=
    {l | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n ∧ Even l.length}
  let O : Set (List ℕ) :=
    {l | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n ∧ Odd l.length}
  have par (l : List ℕ) (hs : ∀ z ∈ l, 2 ≤ z) (hn : l.prod = n) :
      (∀ z ∈ f l, 2 ≤ z) ∧ (f l).prod = n ∧ f (f l) = l ∧
        (Even (f l).length ↔ Odd l.length) ∧ (Odd (f l).length ↔ Even l.length) := by
    obtain ⟨hg, hprod, hi, hpar⟩ := fact l hs (by simpa only [hn] using hd)
    simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero, Nat.odd_iff]
    exact ⟨hg, hprod.trans hn, hi, by omega, by omega⟩
  let toO (l : E) : O := ⟨f l.val, by
    obtain ⟨hg, hp', _, _, ho⟩ := par l.val l.property.1 l.property.2.1
    exact ⟨hg, hp', ho.mpr l.property.2.2⟩⟩
  let toE (l : O) : E := ⟨f l.val, by
    obtain ⟨hg, hp', _, he, _⟩ := par l.val l.property.1 l.property.2.1
    exact ⟨hg, hp', he.mpr l.property.2.2⟩⟩
  change E.ncard = O.ncard
  refine Set.ncard_congr' (S := E) (T := O) ⟨toO, toE, ?_, ?_⟩
  · intro l
    apply Subtype.ext
    change f (f l.val) = l.val
    exact (par l.val l.property.1 l.property.2.1).2.2.1
  · intro l
    apply Subtype.ext
    change f (f l.val) = l.val
    exact (par l.val l.property.1 l.property.2.1).2.2.1

private theorem ordered_balance_of_not_squarefree (n : ℕ) (hn : ¬Squarefree n) :
    {l : List ℕ | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n ∧ Even l.length}.ncard =
      {l : List ℕ | (∀ z ∈ l, 2 ≤ z) ∧ l.prod = n ∧ Odd l.length}.ncard := by
  rw [Nat.squarefree_iff_prime_squarefree] at hn
  push_neg at hn
  obtain ⟨p,hp,hd⟩ := hn
  exact repeated_prime_balance n p hp hd


open scoped BigOperators

private theorem product_squarefree {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : Squarefree (p * q) := by
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  exact (Nat.squarefree_mul hc).2 ⟨hp.squarefree, hq.squarefree⟩

private theorem two_distinct_of_squarefree {n : ℕ} (hs : Squarefree n)
    (hc : n.primeFactors.card = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p*q := by
  obtain ⟨p,q,hpq,he⟩ := Finset.card_eq_two.mp hc
  have hp : p ∈ n.primeFactors := by simp [he]
  have hq : q ∈ n.primeFactors := by simp [he]
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  rw [he, Finset.prod_pair hpq] at hprod
  exact ⟨p, q, Nat.prime_of_mem_primeFactors hp, Nat.prime_of_mem_primeFactors hq,
    hpq, hprod.symm⟩

open scoped BigOperators

private theorem unordered_alternating_count (n : ℕ) (hn : 0 < n) (hs : Squarefree n) :
    let unord : (ℕ → Prop) → ℕ := fun P =>
      {s : Multiset ℕ | (∀ x ∈ s, 2 ≤ x) ∧ s.prod = n ∧ P s.card}.ncard
    (unord Even : ℤ) - (unord Odd : ℤ) =
      ∑ k ∈ Finset.range (n.primeFactors.card + 1),
        (-1 : ℤ)^k * (Nat.stirlingSecond n.primeFactors.card k : ℤ) := by
  classical
  let UF (n k : ℕ) :=
    {s : Multiset ℕ // (∀ a ∈ s, 2 ≤ a) ∧ s.prod = n ∧ s.card = k}

  have prime_mem_factor {p : ℕ} (hp : p.Prime) (s : Multiset ℕ)
      (h : p ∣ s.prod) : ∃ a ∈ s, p ∣ a := by
    induction s using Multiset.induction_on with
    | empty => exact False.elim (hp.one_lt.ne' (Nat.dvd_one.mp (by simpa using h)))
    | cons a t ih =>
      rw [Multiset.prod_cons, hp.dvd_mul] at h
      rcases h with ha | ht
      · exact ⟨a,by simp,ha⟩
      · obtain ⟨b,hb,hbp⟩ := ih ht
        exact ⟨b,by simp [hb],hbp⟩

  have factor_nodup (s : Multiset ℕ) (hg : ∀ a ∈ s, 2 ≤ a)
      (hs : Squarefree s.prod) : s.Nodup := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.prod_cons] at hs
      refine Multiset.nodup_cons.mpr ⟨?_,ih (fun z hz => hg z (by simp [hz])) hs.of_mul_right⟩
      intro ht
      have hc := Nat.coprime_of_squarefree_mul hs
      have hda : a ∣ t.prod := Multiset.dvd_prod ht
      have ha : 2 ≤ a := hg a (by simp)
      have hcop : a.Coprime a := hc.coprime_dvd_right hda
      have he : a = 1 := by simpa [Nat.Coprime] using hcop
      omega

  have one_distinguished_factor {p n : ℕ} (hp : p.Prime)
      (hsq : Squarefree n) {s : Multiset ℕ} (hprod : s.prod = n) (hd : p ∣ n) :
      ∃ a : ℕ, a ∈ s ∧ p ∣ a ∧ ∀ b : ℕ, b ∈ s → p ∣ b → b = a := by
    obtain ⟨a,ha,hpa⟩ := prime_mem_factor hp s (by simpa only [hprod] using hd)
    refine ⟨a,ha,hpa,?_⟩
    intro b hb hpb
    by_contra hbne
    have hb' : b ∈ s.erase a := (Multiset.mem_erase_of_ne hbne).mpr hb
    have hd' : p ∣ (s.erase a).prod := hpb.trans (Multiset.dvd_prod hb')
    have hp2 : p*p ∣ n := by
      rw [← hprod, ← Multiset.prod_erase ha]
      exact mul_dvd_mul hpa hd'
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) hp2

  have member_not_dvd {p m : ℕ} {s : Multiset ℕ}
      (hn : ¬ p ∣ m) (hprod : s.prod = m) (a : ℕ) (ha : a ∈ s) : ¬ p ∣ a := by
    intro hp
    apply hn
    rw [← hprod]
    exact hp.trans (Multiset.dvd_prod ha)

  let insertSingleton {p m k : ℕ} (hp : p.Prime) (t : UF m k) :
      UF (p*m) (k+1) :=
    ⟨p ::ₘ t.val, by
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rcases Multiset.mem_cons.mp ha with rfl | ha
        · exact hp.two_le
        · exact t.property.1 a ha
      · simp [t.property.2.1]
      · simp [t.property.2.2]⟩

  let insertMarked {p m k : ℕ} (hp : p.Prime) (t : UF m k)
      (a : {a : ℕ // a ∈ t.val}) : UF (p*m) k :=
    ⟨p*a.val ::ₘ t.val.erase a.val, by
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rcases Multiset.mem_cons.mp hz with rfl | hz
        · have hh := Nat.mul_le_mul hp.two_le (t.property.1 a.val a.property)
          omega
        · exact t.property.1 z (Multiset.mem_of_mem_erase hz)
      · rw [Multiset.prod_cons, mul_assoc, Multiset.prod_erase a.property, t.property.2.1]
      · rw [Multiset.card_cons, Multiset.card_erase_add_one a.property, t.property.2.2]⟩

  have singleton_surject {p m k : ℕ} (s : UF (p*m) (k+1)) (h : p ∈ s.val) :
      ∃ t : UF m k, p ::ₘ t.val = s.val := by
    refine ⟨⟨s.val.erase p, ?_⟩,Multiset.cons_erase h⟩
    refine ⟨fun z hz => s.property.1 z (Multiset.mem_of_mem_erase hz), ?_, ?_⟩
    · have hh := Multiset.prod_erase h
      rw [s.property.2.1] at hh
      by_cases h0 : p = 0
      · have hp2 := s.property.1 p h
        omega
      · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) hh
    · have hh := Multiset.card_erase_add_one h
      rw [s.property.2.2] at hh
      omega

  have marked_surject {p m k : ℕ} (hp : p.Prime) (s : UF (p*m) (k+1))
      (q : ℕ) (hq : q ∈ s.val) (hqd : p ∣ q) (hqp : q ≠ p) :
      ∃ (t : UF m (k+1)) (a : {a : ℕ // a ∈ t.val}),
        p*a.val ::ₘ t.val.erase a.val = s.val := by
    obtain ⟨r,hr⟩ := hqd
    have hr2 : 2 ≤ r := by
      have hq2 := s.property.1 q hq
      by_contra! h
      interval_cases r <;> simp_all
    have hpr : q * (s.val.erase q).prod = p*m := (Multiset.prod_erase hq).trans s.property.2.1
    have h_eq : r * (s.val.erase q).prod = m := by
      have hleft : q * (s.val.erase q).prod = p * (r * (s.val.erase q).prod) :=
        (congrArg (fun x : ℕ => x * (s.val.erase q).prod) hr).trans (mul_assoc _ _ _)
      exact Nat.eq_of_mul_eq_mul_left hp.pos (hleft.symm.trans hpr)
    have hc : (s.val.erase q).card + 1 = k+1 :=
      (Multiset.card_erase_add_one hq).trans s.property.2.2
    let t : UF m (k+1) := ⟨r ::ₘ s.val.erase q, by
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rcases Multiset.mem_cons.mp hz with rfl | hz
        · exact hr2
        · exact s.property.1 z (Multiset.mem_of_mem_erase hz)
      · simpa only [Multiset.prod_cons] using h_eq
      · simpa only [Multiset.card_cons] using hc⟩
    refine ⟨t, ⟨r, by change r ∈ r ::ₘ s.val.erase q; simp⟩, ?_⟩
    change p*r ::ₘ (r ::ₘ s.val.erase q).erase r = s.val
    rw [Multiset.erase_cons_head, ← hr, Multiset.cons_erase hq]

  let Marked (m k : ℕ) := Σ t : UF m k, {a : ℕ // a ∈ t.val}

  have marked_not_p {p m k : ℕ} (hp : p.Prime) (hnp : ¬p ∣ m) (t : Marked m k) :
      p ∉ (insertMarked hp t.1 t.2).val := by
    intro h
    change p ∈ (p * t.2.val) ::ₘ t.1.val.erase t.2.val at h
    rcases Multiset.mem_cons.mp h with he | he
    · have hh := Nat.mul_le_mul_left p (t.1.property.1 t.2.val t.2.property)
      have h0 := hp.pos
      omega
    · exact member_not_dvd hnp t.1.property.2.1 p (Multiset.mem_of_mem_erase he) dvd_rfl

  let factor_step_equiv {p m : ℕ} (k : ℕ) (hp : p.Prime)
      (hs : Squarefree (p*m)) :
      UF m k ⊕ Marked m (k+1) ≃ UF (p*m) (k+1) := by
    have hn : ¬p ∣ m := by
      intro h
      exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (mul_dvd_mul (dvd_refl p) h)
    let e : UF m k ⊕ Marked m (k+1) → UF (p*m) (k+1) :=
      Sum.elim (insertSingleton hp) (fun t => insertMarked hp t.1 t.2)
    apply Equiv.ofBijective e
    constructor
    · intro x y he
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          have hh := congrArg Subtype.val he
          change p ::ₘ x.val = p ::ₘ y.val at hh
          have hxy : x = y := Subtype.ext ((Multiset.cons_inj_right p).mp hh)
          simp [hxy]
        | inr y =>
          exfalso
          apply marked_not_p hp hn y
          change insertSingleton hp x = insertMarked hp y.1 y.2 at he
          rw [← he]
          simp [insertSingleton]
      | inr x =>
        cases y with
        | inl y =>
          exfalso
          apply marked_not_p hp hn x
          change insertMarked hp x.1 x.2 = insertSingleton hp y at he
          rw [he]
          simp [insertSingleton]
        | inr y =>
          rcases x with ⟨t,a⟩
          rcases y with ⟨u,b⟩
          let w := insertMarked hp t a
          have he' : w = insertMarked hp u b := he
          have hx : p*a.val ∈ w.val := by simp [w,insertMarked]
          have hy : p*b.val ∈ w.val := by rw [he']; simp [insertMarked]
          obtain ⟨v, _, _, huni⟩ := one_distinguished_factor hp hs w.property.2.1
            (dvd_mul_right p m)
          have hv : p*a.val = p*b.val :=
            (huni _ hx (dvd_mul_right _ _)).trans (huni _ hy (dvd_mul_right _ _)).symm
          have ha : a.val = b.val := Nat.eq_of_mul_eq_mul_left hp.pos hv
          have hh := congrArg Subtype.val he'
          change p*a.val ::ₘ t.val.erase a.val = p*b.val ::ₘ u.val.erase b.val at hh
          rw [← ha] at hh
          have heq : t.val.erase a.val = u.val.erase a.val :=
            (Multiset.cons_inj_right (p*a.val)).mp hh
          have hbmem : a.val ∈ u.val := by simpa only [ha] using b.property
          have htu : t = u := by
            apply Subtype.ext
            calc
              t.val = a.val ::ₘ t.val.erase a.val := (Multiset.cons_erase a.property).symm
              _ = a.val ::ₘ u.val.erase a.val := by rw [heq]
              _ = u.val := Multiset.cons_erase hbmem
          subst u
          have hab : a = b := Subtype.ext ha
          subst b
          rfl
    · intro s
      by_cases h : p ∈ s.val
      · obtain ⟨t,ht⟩ := singleton_surject s h
        exact ⟨Sum.inl t,Subtype.ext ht⟩
      · obtain ⟨q,hq,hpqd,_⟩ := one_distinguished_factor hp hs s.property.2.1
          (dvd_mul_right p m)
        have hqp : q ≠ p := fun h' => h (by simpa only [h'] using hq)
        obtain ⟨t,a,ht⟩ := marked_surject hp s q hq hpqd hqp
        exact ⟨Sum.inr ⟨t,a⟩,Subtype.ext ht⟩

  have finite_uf (n k : ℕ) (hs : Squarefree n) : Finite (UF n k) := by
    let tgt := (Finset.range (n+1)).powerset
    let f (t : UF n k) : ↥tgt :=
      ⟨⟨t.val,factor_nodup t.val t.property.1 (by simpa only [t.property.2.1] using hs)⟩, by
        apply Finset.mem_powerset.mpr
        intro a ha
        apply Finset.mem_range.mpr
        have hd : a ∣ n := by rw [← t.property.2.1]; exact Multiset.dvd_prod ha
        have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd
        omega⟩
    exact Finite.of_injective f (fun a b e =>
      Subtype.ext (congrArg (fun t : ↥tgt => t.val.val) e))

  have mark_card (m k : ℕ) (hs : Squarefree m) (t : UF m k) :
      Nat.card {a : ℕ // a ∈ t.val} = k := by
    let f : Finset ℕ := ⟨t.val,
      factor_nodup t.val t.property.1 (by simpa only [t.property.2.1] using hs)⟩
    change Nat.card (↥f) = k
    rw [Nat.card_eq_finsetCard]
    exact t.property.2.2

  have factor_recurrence {p m : ℕ} (k : ℕ) (hp : p.Prime)
      (hs : Squarefree (p*m)) :
      Nat.card (UF (p*m) (k+1)) =
        Nat.card (UF m k) + (k+1) * Nat.card (UF m (k+1)) := by
    have hm := hs.of_mul_right
    letI : Finite (UF m k) := finite_uf m k hm
    letI : Finite (UF m (k+1)) := finite_uf m (k+1) hm
    letI : Fintype (UF m (k+1)) := Fintype.ofFinite _
    letI fm (t : UF m (k+1)) : Finite {a : ℕ // a ∈ t.val} := by
      let s : Finset ℕ := ⟨t.val,
        factor_nodup t.val t.property.1 (by simpa only [t.property.2.1] using hm)⟩
      change Finite (↥s)
      infer_instance
    letI : Finite (Marked m (k+1)) := by unfold Marked; infer_instance
    calc
      Nat.card (UF (p*m) (k+1)) = Nat.card (UF m k ⊕ Marked m (k+1)) :=
        (Nat.card_congr (factor_step_equiv k hp hs)).symm
      _ = Nat.card (UF m k) + Nat.card (Marked m (k+1)) := Nat.card_sum
      _ = Nat.card (UF m k) + (k+1) * Nat.card (UF m (k+1)) := by
        congr 1
        unfold Marked
        rw [Nat.card_sigma]
        simp only [mark_card m (k+1) hm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          Nat.card_eq_fintype_card, mul_comm] <;> rfl

  have factor_at_one (s : Multiset ℕ) (h : ∀ a ∈ s, 2 ≤ a) (hp : s.prod = 1) :
      s = 0 := by
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons a t _ =>
      have ha := h a (by simp)
      have hd : a ∣ (1 : ℕ) := by rw [← hp]; apply Multiset.dvd_prod; simp
      have hh := Nat.dvd_one.mp hd
      omega

  have zero_factors (n : ℕ) (h : n ≠ 1) : Nat.card (UF n 0) = 0 := by
    have zz : IsEmpty (UF n 0) := ⟨fun s => by
      apply h
      have hzero := Multiset.card_eq_zero.mp s.property.2.2
      simpa [hzero] using s.property.2.1.symm⟩
    exact Nat.card_eq_zero.mpr (Or.inl zz)

  have factor_number (n : ℕ) (hs : Squarefree n) (k : ℕ) :
      Nat.card (UF n k) = Nat.stirlingSecond n.primeFactors.card k := by
    induction n using Nat.strong_induction_on generalizing k with
    | h n ih =>
      by_cases h : n = 1
      · subst n
        simp only [Nat.primeFactors_one, Finset.card_empty]
        cases k with
        | zero =>
          rw [Nat.stirlingSecond_zero, Nat.card_eq_one_iff_exists]
          refine ⟨⟨0,by simp⟩,?_⟩
          intro s
          exact Subtype.ext (factor_at_one s.val s.property.1 s.property.2.1)
        | succ k =>
          rw [Nat.stirlingSecond_zero_succ]
          refine Nat.card_eq_zero.mpr (Or.inl ⟨fun s => ?_⟩)
          have hzero := factor_at_one s.val s.property.1 s.property.2.1
          have hc := s.property.2.2
          simp [hzero] at hc
      · obtain ⟨p,hp,hm⟩ := Nat.exists_prime_and_dvd h
        obtain ⟨m,hnm⟩ := hm
        have hm0 : m ≠ 0 := by
          intro he
          exact hs.ne_zero (by simp [hnm,he])
        have hless : m < n := by
          have hp2 := Nat.mul_le_mul_right m hp.two_le
          omega
        have hspm : Squarefree (p*m) := by simpa only [hnm] using hs
        have hsm := hspm.of_mul_right
        have hpn : p ∉ m.primeFactors := by
          intro hmem
          have hd := Nat.dvd_of_mem_primeFactors hmem
          exact (Nat.squarefree_iff_prime_squarefree.mp hspm p hp) (mul_dvd_mul (dvd_refl p) hd)
        have hcard : n.primeFactors.card = m.primeFactors.card+1 := by
          rw [hnm, Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
          rw [Finset.singleton_union, Finset.card_insert_of_notMem hpn]
        cases k with
        | zero => rw [zero_factors n h,hcard,Nat.stirlingSecond_succ_zero]
        | succ k =>
          rw [hcard, Nat.stirlingSecond_succ_succ]
          rw [hnm, factor_recurrence k hp hspm, ih m hless hsm k, ih m hless hsm (k+1)]
          omega

  let F : Finset (Multiset ℕ) :=
    ((Finset.range (n+1)).powerset.image Finset.val).filter
      (fun s => (∀ a ∈ s, 2 ≤ a) ∧ s.prod = n)
  have hmemF (s : Multiset ℕ) : s ∈ F ↔ (∀ a ∈ s, 2 ≤ a) ∧ s.prod = n := by
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · rintro ⟨hl, hp⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_,hl,hp⟩
      apply Finset.mem_image.mpr
      let g : Finset ℕ := ⟨s,factor_nodup s hl (by simpa only [hp] using hs)⟩
      refine ⟨g, ?_, rfl⟩
      apply Finset.mem_powerset.mpr
      intro a ha
      apply Finset.mem_range.mpr
      have hd : a ∣ n := by rw [← hp]; exact Multiset.dvd_prod ha
      exact Nat.lt_succ_of_le (Nat.le_of_dvd hn hd)
  have hcard (P : ℕ → Prop) [DecidablePred P] :
      {s : Multiset ℕ | (∀ a ∈ s, 2 ≤ a) ∧ s.prod = n ∧ P s.card}.ncard =
        (F.filter (fun s => P s.card)).card := by
    have e : {s : Multiset ℕ | (∀ a ∈ s, 2 ≤ a) ∧ s.prod = n ∧ P s.card} =
        (↑(F.filter (fun s => P s.card)) : Set (Multiset ℕ)) := by
      ext s
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, hmemF, and_assoc]
    rw [e, Set.ncard_coe_finset]
  have hsize (k : ℕ) :
      (F.filter (fun s => s.card = k)).card = Nat.stirlingSecond n.primeFactors.card k := by
    have he := hcard (fun j => j = k)
    change Nat.card (UF n k) = (F.filter (fun s => s.card = k)).card at he
    rw [← he, factor_number n hs k]
  have hbound : ∀ s ∈ F, s.card ∈ Finset.range (n.primeFactors.card+1) := by
    intro s h
    apply Finset.mem_range.mpr
    by_contra! hle
    have hp : 0 < (F.filter (fun t => t.card = s.card)).card :=
      Finset.card_pos.mpr ⟨s,Finset.mem_filter.mpr ⟨h,rfl⟩⟩
    rw [hsize, Nat.stirlingSecond_eq_zero_of_lt (by omega)] at hp
    omega
  have signed : ∑ s ∈ F, (-1 : ℤ)^s.card =
      ((F.filter (fun s => Even s.card)).card : ℤ) -
      ((F.filter (fun s => Odd s.card)).card : ℤ) := by
    calc
      _ = ∑ s ∈ F, ((if Even s.card then (1 : ℤ) else 0) -
          (if Odd s.card then (1 : ℤ) else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro s _
        by_cases he : Even s.card
        · have ho : ¬ Odd s.card := Nat.not_odd_iff_even.mpr he
          rw [he.neg_one_pow]
          simp [he,ho]
        · have ho : Odd s.card := Nat.not_even_iff_odd.mp he
          rw [ho.neg_one_pow]
          simp [he,ho]
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change ({s : Multiset ℕ | (∀ a ∈ s, 2 ≤ a) ∧ s.prod = n ∧ Even s.card}.ncard : ℤ) -
      ({s : Multiset ℕ | (∀ a ∈ s, 2 ≤ a) ∧ s.prod = n ∧ Odd s.card}.ncard : ℤ) = _
  rw [hcard Even, hcard Odd, ← signed]
  rw [← Finset.sum_fiberwise_of_maps_to' hbound (fun k : ℕ => (-1 : ℤ)^k)]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Finset.sum_const, nsmul_eq_mul, hsize, mul_comm]


private theorem wilf_weighted_succ {R : Type*} [CommRing R] (f : R → R) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1+1), f (k : R) * (-1)^k * (Nat.stirlingSecond (n+1) k : R)) =
    ∑ k ∈ Finset.range (n+1), ((k : R) * f (k : R) - f ((k : R)+1)) *
      (-1)^k * (Nat.stirlingSecond n k : R) := by
  let action (f : R → R) (x : R) : R :=
      x * f x - f (x + 1)

  let weighted (f : R → R) (n : ℕ) : R :=
      ∑ k ∈ Finset.range (n+1), f (k : R) * (-1)^k * (Nat.stirlingSecond n k : R)

  let A (k : ℕ) : R :=
    f (k : R) * (-1)^k * ((k : R) * (Nat.stirlingSecond n k : R))
  let B (k : ℕ) : R :=
    f ((k : R) + 1) * (-1)^k * (Nat.stirlingSecond n k : R)
  have f₀ : A 0 = 0 := by simp [A]
  have f₁ : A (n+1) = 0 := by
    simp [A, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
  have shifted : (∑ k ∈ Finset.range (n+1), A (k+1)) =
      ∑ k ∈ Finset.range (n+1), A k := by
    have s₁ := Finset.sum_range_succ' A (n+1)
    have s₂ := Finset.sum_range_succ A (n+1)
    rw [f₀, add_zero] at s₁
    rw [f₁, add_zero] at s₂
    exact s₁.symm.trans s₂
  change weighted f (n+1) = weighted (action f) n
  calc
    weighted f (n+1) =
        ∑ k ∈ Finset.range (n+1), (A (k+1) - B k) := by
      simp only [weighted]
      rw [Finset.sum_range_succ']
      simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.stirlingSecond_succ_succ]
      simp only [A, B, Nat.cast_add, Nat.cast_one, Nat.cast_mul, pow_succ]
      ring
    _ = (∑ k ∈ Finset.range (n+1), A k) -
        ∑ k ∈ Finset.range (n+1), B k := by rw [Finset.sum_sub_distrib, shifted]
    _ = weighted (action f) n := by
      simp only [weighted]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [A, B, action]
      ring

private theorem modular_window_period {A : Type*} (shift : A → A)
    (s : ℕ → A) (hs : ∀ n, s (n+1) = shift (s n)) (p : ℕ)
    (hp : s p = s 0) : ∀ n, s n = s (n % p) := by
  have per (n : ℕ) : s (n+p) = s n := by
    induction n with
    | zero => simpa only [zero_add] using hp
    | succ n ih =>
      rw [show n+1+p = (n+p)+1 by omega, hs, hs, ih]
  have move (q r : ℕ) : s (q*p+r) = s r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, show q*p+p+r = (q*p+r)+p by omega, per, ih]
  intro n
  exact (congrArg s (by
    calc
      n = n % p + p * (n/p) := (Nat.mod_add_div n p).symm
      _ = (n/p)*p + (n%p) := by ac_rfl)).trans (move _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem combine (n : ℕ)
    (h3 : n % 26 = 2 ∨ n % 26 = 6 ∨ n % 26 = 7 ∨ n % 26 = 9 ∨
      n % 26 = 15 ∨ n % 26 = 19 ∨ n % 26 = 20 ∨ n % 26 = 22)
    (h8 : n % 24 = 2 ∨ n % 24 = 14) :
    n % 156 = 2 ∨ n % 156 = 74 ∨ n % 156 = 98 ∨ n % 156 = 110 := by
  have small : ∀ x : Fin 312,
      (x.val % 26 = 2 ∨ x.val % 26 = 6 ∨ x.val % 26 = 7 ∨ x.val % 26 = 9 ∨
       x.val % 26 = 15 ∨ x.val % 26 = 19 ∨ x.val % 26 = 20 ∨ x.val % 26 = 22) →
      (x.val % 24 = 2 ∨ x.val % 24 = 14) →
      x.val % 156 = 2 ∨ x.val % 156 = 74 ∨ x.val % 156 = 98 ∨ x.val % 156 = 110 := by decide
  have he3 : n % 312 % 26 = n % 26 := Nat.mod_mod_of_dvd _ (by decide)
  have he8 : n % 312 % 24 = n % 24 := Nat.mod_mod_of_dvd _ (by decide)
  have he156 : n % 312 % 156 = n % 156 := Nat.mod_mod_of_dvd _ (by decide)
  have h := small ⟨n % 312, Nat.mod_lt _ (by decide)⟩ (by simpa only [he3] using h3)
    (by simpa only [he8] using h8)
  simpa only [he156] using h

-- Check the finite orbit separately, without the large local proof context.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem state5_period_certificate :
    Nat.rec (motive := fun _ => ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5)
      (1, -1, 0, 1, 1) (fun _ s => match s with | (a, b, c, d, e) => (b, c, d, e, b - a))
      1562 = (1, -1, 0, 1, 1) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem wilf_zero_modular (m : ℕ)
    (hz : (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (Nat.stirlingSecond m k : ℤ)) = 0) :
    (m % 156 = 2 ∨ m % 156 = 74 ∨ m % 156 = 98 ∨ m % 156 = 110) ∧
    (let state5 : ℕ → (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
       Nat.rec (1, -1, 0, 1, 1) (fun _ s => match s with | (a, b, c, d, e) => (b, c, d, e, b - a))
     (state5 (m % 1562)).1 = 0) := by
  let action {R : Type} [CommRing R] (f : R → R) (x : R) : R :=
      x * f x - f (x + 1)

  let weighted {R : Type} [CommRing R] (f : R → R) (n : ℕ) : R :=
      ∑ k ∈ Finset.range (n+1), f (k : R) * (-1)^k * (Nat.stirlingSecond n k : R)
  have weighted_succ {R : Type} [CommRing R] (f : R → R) (n : ℕ) :
      weighted f (n+1) = weighted (action f) n := by
    exact wilf_weighted_succ f n
  have next_weight_1 {R : Type} [CommRing R] : action (fun _ : R => 1) = fun x => x-1 := by
    funext x
    simp [action]
  have next_weight_2 {R : Type} [CommRing R] : action (fun x : R => x-1) = fun x => x^2-2*x := by
    funext x
    simp only [action]
    ring
  have next_weight_3 {R : Type} [CommRing R] :
      action (fun x : R => x^2-2*x) = fun x => x^3-3*x^2+1 := by
    funext x
    simp only [action]
    ring

  have next_weight_4 {R : Type} [CommRing R] :
      action (fun x : R => x^3-3*x^2+1) = fun x => x^4-4*x^3+4*x+1 := by
    funext x
    simp only [action]
    ring

  have w1 {R : Type} [CommRing R] (n : ℕ) :
      weighted (fun _ : R => 1) (n+1) = weighted (fun x : R => x-1) n := by
    calc
      _ = weighted (action (fun _ : R => 1)) n := weighted_succ (fun _ : R => 1) n
      _ = _ := congrArg (fun f : R → R => weighted f n) (next_weight_1 (R := R))
  have w2 {R : Type} [CommRing R] (n : ℕ) :
      weighted (fun _ : R => 1) (n+2) = weighted (fun x : R => x^2-2*x) n := by
    calc
      _ = weighted (fun x : R => x-1) (n+1) := w1 (n+1)
      _ = weighted (action (fun x : R => x-1)) n := weighted_succ (fun x : R => x-1) n
      _ = _ := congrArg (fun f : R → R => weighted f n) (next_weight_2 (R := R))
  have w3 {R : Type} [CommRing R] (n : ℕ) :
      weighted (fun _ : R => 1) (n+3) = weighted (fun x : R => x^3-3*x^2+1) n := by
    calc
      _ = weighted (fun x : R => x^2-2*x) (n+1) := w2 (n+1)
      _ = weighted (action (fun x : R => x^2-2*x)) n := weighted_succ (fun x : R => x^2-2*x) n
      _ = _ := congrArg (fun f : R → R => weighted f n) (next_weight_3 (R := R))
  have w4 {R : Type} [CommRing R] (n : ℕ) :
      weighted (fun _ : R => 1) (n+4) = weighted (fun x : R => x^4-4*x^3+4*x+1) n := by
    calc
      _ = weighted (fun x : R => x^3-3*x^2+1) (n+1) := w3 (n+1)
      _ = weighted (action (fun x : R => x^3-3*x^2+1)) n := weighted_succ (fun x : R => x^3-3*x^2+1) n
      _ = _ := congrArg (fun f : R → R => weighted f n) (next_weight_4 (R := R))
  have recurrence3 (n : ℕ) :
      weighted (fun _ : ZMod 3 => 1) (n+3) =
        weighted (fun _ : ZMod 3 => 1) (n+1) - weighted (fun _ : ZMod 3 => 1) n := by
    have hp : ∀ x : ZMod 3, x^3-3*x^2+1 = (x-1)-1 := by decide
    rw [w3, w1]
    simp only [weighted]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hp]
    ring

  have recurrence8 (n : ℕ) :
      weighted (fun _ : ZMod 8 => 1) (n+4) =
        7 * weighted (fun _ : ZMod 8 => 1) n + 3 * weighted (fun _ : ZMod 8 => 1) (n+2)
          + 2 * weighted (fun _ : ZMod 8 => 1) (n+3) := by
    have hp : ∀ x : ZMod 8, x^4-4*x^3+4*x+1 =
        7 + 3*(x^2-2*x) + 2*(x^3-3*x^2+1) := by decide
    rw [w4, w2, w3]
    simp only [weighted]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hp]
    ring

  have weighted_touchard (n : ℕ) :
      weighted (fun _ : ZMod 5 => 1) (n+5) =
        weighted (fun _ => 1) (n+1) - weighted (fun _ => 1) n := by
    have hp : ∀ x : ZMod 5, x^5 = x := by decide
    have a₁ : action (fun _ : ZMod 5 => 1) = fun x => x-1 := by
      funext x
      simp [action]
    have a₂ : action (fun x : ZMod 5 => x-1) = fun x => x^2-2*x := by
      funext x
      simp only [action]
      ring
    have a₃ : action (fun x : ZMod 5 => x^2-2*x) = fun x => x^3-3*x^2+1 := by
      funext x
      simp only [action]
      ring
    have a₄ : action (fun x : ZMod 5 => x^3-3*x^2+1) = fun x => x^4-4*x^3+4*x+1 := by
      funext x
      simp only [action]
      ring
    have a₅ : action (fun x : ZMod 5 => x^4-4*x^3+4*x+1) = fun x => x-2 := by
      funext x
      calc
        _ = x^5 - 5*x^4 + 10*x^2 + 5*x - 2 := by simp only [action]; ring
        _ = x-2 := by
          have h5 : (5 : ZMod 5) = 0 := by decide
          have h10 : (10 : ZMod 5) = 0 := by decide
          simp only [hp x, h5, h10, zero_mul, sub_zero, add_zero]
    have w : weighted (fun x : ZMod 5 => x-2) n =
        weighted (action (fun _ => 1)) n - weighted (fun _ => 1) n := by
      simp only [weighted]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [action]
      ring
    have h : weighted (fun _ : ZMod 5 => 1) (n+5) = weighted (fun x => x-2) n := by
      calc
        _ = weighted (fun x : ZMod 5 => x^4-4*x^3+4*x+1) (n+1) := w4 (n+1)
        _ = weighted (action (fun x : ZMod 5 => x^4-4*x^3+4*x+1)) n :=
          weighted_succ (fun x : ZMod 5 => x^4-4*x^3+4*x+1) n
        _ = _ := congrArg (fun f : ZMod 5 → ZMod 5 => weighted f n) a₅
    rw [h, w]
    exact congrArg (fun z : ZMod 5 => z - weighted (fun _ : ZMod 5 => 1) n)
      (weighted_succ (fun _ : ZMod 5 => 1) n).symm

  let step3 : (ZMod 3 × ZMod 3 × ZMod 3) → (ZMod 3 × ZMod 3 × ZMod 3) :=
    fun | (a, b, c) => (b, c, b - a)
  let state3 : ℕ → (ZMod 3 × ZMod 3 × ZMod 3) :=
    Nat.rec (1, -1, 0) (fun _ s => match s with | (a, b, c) => (b, c, b - a))

  have modzero3 (u : ℕ → ZMod 3)
      (h0 : u 0 = 1)    (h1 : u 1 = -1)    (h2 : u 2 = 0)
      (step : ∀ n, u (n+3) = u (n+1) - u n) (n : ℕ) (hz : u n = 0) :
      n % 26 = 2 ∨ n % 26 = 6 ∨ n % 26 = 7 ∨ n % 26 = 9 ∨ n % 26 = 15 ∨ n % 26 = 19 ∨ n % 26 = 20 ∨ n % 26 = 22 := by
    have win (k : ℕ) : state3 k = (u k, u (k+1), u (k+2)) := by
      induction k with
      | zero => simp [state3, h0, h1, h2]
      | succ k ih =>
        rw [show state3 (k+1) = step3 (state3 k) by rfl, ih]
        change (u (k+1), u (k+2), u (k+1) - u k) =
          (u (k+1), u (k+2), u (k+3))
        rw [step]
    have per := modular_window_period step3 state3 (fun _ => rfl) 26 (by decide)
    have hc : (state3 (n % 26)).1 = 0 := by rw [← per n, win, hz]
    have H : ∀ x : Fin 26, (state3 x.val).1 = 0 →
        x.val = 2 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 9 ∨ x.val = 15 ∨ x.val = 19 ∨ x.val = 20 ∨ x.val = 22 := by decide
    exact H ⟨n % 26, Nat.mod_lt _ (by decide)⟩ hc

  let step8 : (ZMod 8 × ZMod 8 × ZMod 8 × ZMod 8) → (ZMod 8 × ZMod 8 × ZMod 8 × ZMod 8) :=
    fun | (a, b, c, d) => (b, c, d, 7*a+3*c+2*d)
  let state8 : ℕ → (ZMod 8 × ZMod 8 × ZMod 8 × ZMod 8) :=
    Nat.rec (1, -1, 0, 1) (fun _ s => match s with | (a, b, c, d) => (b, c, d, 7*a+3*c+2*d))

  have modzero8 (u : ℕ → ZMod 8)
      (h0 : u 0 = 1)    (h1 : u 1 = -1)    (h2 : u 2 = 0)    (h3 : u 3 = 1)
      (step : ∀ n, u (n+4) = 7*u n+3*u (n+2)+2*u (n+3)) (n : ℕ) (hz : u n = 0) :
      n % 24 = 2 ∨ n % 24 = 14 := by
    have win (k : ℕ) : state8 k = (u k, u (k+1), u (k+2), u (k+3)) := by
      induction k with
      | zero => simp [state8, h0, h1, h2, h3]
      | succ k ih =>
        rw [show state8 (k+1) = step8 (state8 k) by rfl, ih]
        change (u (k+1), u (k+2), u (k+3), 7*u k+3*u (k+2)+2*u (k+3)) =
          (u (k+1), u (k+2), u (k+3), u (k+4))
        rw [step]
    have per := modular_window_period step8 state8 (fun _ => rfl) 24 (by decide)
    have hc : (state8 (n % 24)).1 = 0 := by rw [← per n, win, hz]
    have H : ∀ x : Fin 24, (state8 x.val).1 = 0 →
        x.val = 2 ∨ x.val = 14 := by decide
    exact H ⟨n % 24, Nat.mod_lt _ (by decide)⟩ hc

  let step5 : (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) → (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
    fun | (a, b, c, d, e) => (b, c, d, e, b - a)
  let state5 : ℕ → (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
    Nat.rec (1, -1, 0, 1, 1) (fun _ s => match s with | (a, b, c, d, e) => (b, c, d, e, b - a))

  have state5_eq_windows (u : ℕ → ZMod 5)
      (h0 : u 0 = 1) (h1 : u 1 = -1) (h2 : u 2 = 0)
      (h3 : u 3 = 1) (h4 : u 4 = 1)
      (step : ∀ n, u (n + 5) = u (n + 1) - u n) (n : ℕ) :
      state5 n = (u n, u (n+1), u (n+2), u (n+3), u (n+4)) := by
    induction n with
    | zero => simp [state5, h0, h1, h2, h3, h4]
    | succ n ih =>
      rw [show state5 (n+1) = step5 (state5 n) by rfl, ih]
      change (u (n+1), u (n+2), u (n+3), u (n+4), u (n+1) - u n) =
        (u (n+1), u (n+2), u (n+3), u (n+4), u (n+5))
      rw [step]
  have cast_zero {R : Type} [CommRing R] : weighted (fun _ : R => 1) m = 0 := by
    let f : ℤ →+* R := Int.castRingHom R
    have hc : f (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (m.stirlingSecond k : ℤ)) = f 0 :=
      congrArg (fun z : ℤ => f z) hz
    rw [map_sum, map_zero] at hc
    calc
      weighted (fun _ : R => 1) m =
          ∑ k ∈ Finset.range (m+1), f ((-1 : ℤ)^k * (m.stirlingSecond k : ℤ)) := by
        simp only [weighted, one_mul]
        apply Finset.sum_congr rfl
        intro k _
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      _ = 0 := hc
  let u3 (n : ℕ) := weighted (fun _ : ZMod 3 => 1) n
  let u8 (n : ℕ) := weighted (fun _ : ZMod 8 => 1) n
  let u5 (n : ℕ) := weighted (fun _ : ZMod 5 => 1) n
  have c3 := modzero3 u3 (by decide) (by decide) (by decide) recurrence3 m cast_zero
  have c8 := modzero8 u8 (by decide) (by decide) (by decide) (by decide) recurrence8 m cast_zero
  refine ⟨combine m c3 c8, ?_⟩
  have initial5 : state5 1562 = state5 0 := state5_period_certificate
  have p5 := modular_window_period step5 state5 (fun _ => rfl) 1562 initial5
  have w5 := state5_eq_windows u5 (by decide) (by decide) (by decide) (by decide) (by decide)
    weighted_touchard m
  have hz5 : u5 m = 0 := cast_zero
  change (state5 (m % 1562)).1 = 0
  rw [← p5 m, w5, hz5]

/-- Wilf nonvanishing in the surviving class 2 modulo 156 and the zero window modulo 5. -/
def H1 : Prop := ∀ m : ℕ, m % 156 = 2 →
  (let state5 : ℕ → (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
     Nat.rec (1, -1, 0, 1, 1) (fun _ s => match s with | (a, b, c, d, e) => (b, c, d, e, b - a))
   (state5 (m % 1562)).1 = 0) →
  (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (Nat.stirlingSecond m k : ℤ)) = 0 →
  m = 2

/-- Wilf nonvanishing in the surviving class 74 modulo 156 and the zero window modulo 5. -/
def H2 : Prop := ∀ m : ℕ, m % 156 = 74 →
  (let state5 : ℕ → (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
     Nat.rec (1, -1, 0, 1, 1) (fun _ s => match s with | (a, b, c, d, e) => (b, c, d, e, b - a))
   (state5 (m % 1562)).1 = 0) →
  (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (Nat.stirlingSecond m k : ℤ)) = 0 →
  m = 2

/-- Wilf nonvanishing in the surviving class 98 modulo 156 and the zero window modulo 5. -/
def H3 : Prop := ∀ m : ℕ, m % 156 = 98 →
  (let state5 : ℕ → (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
     Nat.rec (1, -1, 0, 1, 1) (fun _ s => match s with | (a, b, c, d, e) => (b, c, d, e, b - a))
   (state5 (m % 1562)).1 = 0) →
  (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (Nat.stirlingSecond m k : ℤ)) = 0 →
  m = 2

/-- Wilf nonvanishing in the surviving class 110 modulo 156 and the zero window modulo 5. -/
def H4 : Prop := ∀ m : ℕ, m % 156 = 110 →
  (let state5 : ℕ → (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
     Nat.rec (1, -1, 0, 1, 1) (fun _ s => match s with | (a, b, c, d, e) => (b, c, d, e, b - a))
   (state5 (m % 1562)).1 = 0) →
  (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (Nat.stirlingSecond m k : ℤ)) = 0 →
  m = 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a349931.main := by
  intro hwilf1 hwilf2 hwilf3 hwilf4
  let unord : ℕ → (ℕ → Prop) → ℕ := fun n P =>
    {s : Multiset ℕ | (∀ x ∈ s, 2 ≤ x) ∧ s.prod = n ∧ P (Multiset.card s)}.ncard
  let ord : ℕ → (ℕ → Prop) → ℕ := fun n P =>
    {l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n ∧ P l.length}.ncard
  change {n : ℕ | 0 < n ∧ unord n Even = unord n Odd ∧ ord n Even = ord n Odd} =
      {n : ℕ | 0 < n ∧ unord n Even = unord n Odd} \
        {n : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p*q}
  ext n
  change (0 < n ∧ unord n Even = unord n Odd ∧ ord n Even = ord n Odd) ↔
    ((0 < n ∧ unord n Even = unord n Odd) ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p*q)
  constructor
  · rintro ⟨hn, hu, ho⟩
    refine ⟨⟨hn, hu⟩, ?_⟩
    rintro ⟨p,q,hp,hq,hne,hpq⟩
    have hs : Squarefree n := by rw [hpq]; exact product_squarefree hp hq hne
    exact ordered_not_balance_of_squarefree n hs ho
  · rintro ⟨⟨hn, hu⟩, hnon⟩
    refine ⟨hn, hu, ordered_balance_of_not_squarefree n ?_⟩
    intro hs
    have hc := unordered_alternating_count n hn hs
    change (unord n Even : ℤ) - (unord n Odd : ℤ) = _ at hc
    rw [hu, sub_self] at hc
    obtain ⟨hc156, hc5⟩ := wilf_zero_modular _ hc.symm
    have htwo : n.primeFactors.card = 2 := by
      rcases hc156 with h | h | h | h
      · exact hwilf1 _ h hc5 hc.symm
      · exact hwilf2 _ h hc5 hc.symm
      · exact hwilf3 _ h hc5 hc.symm
      · exact hwilf4 _ h hc5 hc.symm
    exact hnon (two_distinct_of_squarefree hs htwo)

end OMA.R_oeis_a349931_R3
