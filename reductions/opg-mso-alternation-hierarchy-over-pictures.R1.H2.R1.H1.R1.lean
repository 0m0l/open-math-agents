import OMAReductions.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1

/-! Compile a finite Boolean combination of local pattern counts into one grid rule.
The witnesses occupy disjoint blocks. Each block exposes its answer at every pixel,
so the final truth table can be evaluated at the centre without another marking. -/

namespace OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1_H1_R1

open OMA.S_opg_mso_alternation_hierarchy_over_pictures
open OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1

/-- Bounded degree locality in terms of threshold counts of square windows. -/
def H1 : Prop :=
  ∀ c m : ℕ, 0 < c → ∀ φ : (pixelLanguage c m).Sentence, ∃ d : ℕ,
  let Off := Fin (d+1) × Fin (d+1)
  let Pattern := (Off × Off → Fin c × (Fin m → Prop) → Prop) → Prop
  let count (n : ℕ) (P : Picture n c) (M : Fin m → Set (Pixel n)) (f : Pattern) (t : ℕ) :=
    ∃ S : Finset (Pixel n), t ≤ S.card ∧ ∀ p ∈ S, f (fun o z =>
      ∃ q : Pixel n, p.1.val + o.1.1.val = q.1.val + o.1.2.val ∧
        p.2.val + o.2.1.val = q.2.val + o.2.2.val ∧ (P q, fun j => q ∈ M j) = z)
  ∃ b T : ℕ, ∃ f : Fin b → Pattern, ∃ t : Fin b → ℕ, (∀ j, t j ≤ T) ∧
    ∃ test : (Fin b → Prop) → Prop, ∀ n : ℕ, 0 < n → ∀ (P : Picture n c)
      (M : Fin m → Set (Pixel n)),
      (letI := pixelStructure P M; φ.Realize (Pixel n)) ↔ test (fun j => count n P M (f j) (t j))

/-- Certify a single threshold bit, with width uniform over the bounded window tests. -/
def H2 : Prop :=
  let Adj (n : ℕ) (p q : Pixel n) : Option (Bool × Bool) → Prop := fun dir =>
    match dir with
    | none => p = q
    | some (false, false) => p.1 = q.1 ∧ p.2.val + 1 = q.2.val
    | some (false, true) => q.1 = p.1 ∧ q.2.val + 1 = p.2.val
    | some (true, false) => p.2 = q.2 ∧ p.1.val + 1 = q.1.val
    | some (true, true) => q.2 = p.2 ∧ q.1.val + 1 = p.1.val
  let Rule (c m : ℕ) :=
    ((Option (Bool × Bool) × Fin c × (Fin m → Prop)) → Prop) → Prop
  let check (c m n : ℕ) (P : Picture n c) (M : Fin m → Set (Pixel n)) (R : Rule c m) :=
    ∀ p : Pixel n, R (fun dt => ∃ q : Pixel n, Adj n p q dt.1 ∧
      (P q, fun i => q ∈ M i) = dt.2)
  ∀ c m : ℕ, 0 < c → ∀ d T : ℕ,
  let Off := Fin (d+1) × Fin (d+1)
  let Pattern := (Off × Off → Fin c × (Fin m → Prop) → Prop) → Prop
  let count (n : ℕ) (P : Picture n c) (M : Fin m → Set (Pixel n)) (f : Pattern) (t : ℕ) :=
    ∃ S : Finset (Pixel n), t ≤ S.card ∧ ∀ p ∈ S, f (fun o z =>
      ∃ q : Pixel n, p.1.val + o.1.1.val = q.1.val + o.1.2.val ∧
        p.2.val + o.2.1.val = q.2.val + o.2.2.val ∧ (P q, fun j => q ∈ M j) = z)
  ∃ a : ℕ, ∃ i : Fin a, ∀ f : Pattern, ∀ t ≤ T, ∃ R : Rule c (a + m),
    ∀ n : ℕ, 0 < n → ∀ (P : Picture n c) (M : Fin m → Set (Pixel n)),
      (∃ A : Fin a → Set (Pixel n), check c (a+m) n P (Fin.append A M) R) ∧
      ∀ A : Fin a → Set (Pixel n), check c (a+m) n P (Fin.append A M) R →
        ∀ p : Pixel n, p ∈ A i ↔ count n P M f t

theorem main : H1 → H2 → OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1.H1 := by
  classical
  intro locality certify
  let Adj (n : ℕ) (p q : Pixel n) : Option (Bool × Bool) → Prop := fun dir =>
    match dir with
    | none => p = q
    | some (false, false) => p.1 = q.1 ∧ p.2.val + 1 = q.2.val
    | some (false, true) => q.1 = p.1 ∧ q.2.val + 1 = p.2.val
    | some (true, false) => p.2 = q.2 ∧ p.1.val + 1 = q.1.val
    | some (true, true) => q.2 = p.2 ∧ q.1.val + 1 = p.1.val
  let Rule (c m : ℕ) :=
    ((Option (Bool × Bool) × Fin c × (Fin m → Prop)) → Prop) → Prop
  let check (c m n : ℕ) (P : Picture n c) (M : Fin m → Set (Pixel n)) (R : Rule c m) :=
    ∀ p : Pixel n, R (fun dt => ∃ q : Pixel n, Adj n p q dt.1 ∧
      (P q, fun i => q ∈ M i) = dt.2)
  intro c m hc φ
  obtain ⟨d,b,T,f,t,ht,test,hφ⟩ := locality c m hc φ
  let Off := Fin (d+1) × Fin (d+1)
  let Pattern := (Off × Off → Fin c × (Fin m → Prop) → Prop) → Prop
  let count (n : ℕ) (P : Picture n c) (M : Fin m → Set (Pixel n)) (f : Pattern) (t : ℕ) :=
    ∃ S : Finset (Pixel n), t ≤ S.card ∧ ∀ p ∈ S, f (fun o z =>
      ∃ q : Pixel n, p.1.val + o.1.1.val = q.1.val + o.1.2.val ∧
        p.2.val + o.2.1.val = q.2.val + o.2.2.val ∧ (P q, fun j => q ∈ M j) = z)
  obtain ⟨a,i,hr⟩ := certify c m hc d T
  choose R hR using fun j : Fin b => hr (f j) (t j) (ht j)
  let L := Fintype.card (Fin b × Fin a)
  let e : (Fin b × Fin a) ≃ Fin L := Fintype.equivFin _
  let s := fun (j : Fin b) (x : Fin a) => Fin.castAdd m (e (j,x))
  choose U hU using fun j : Fin b => restrict_table (s j) (Fin.natAdd L) (R j)
  let out : Rule c (L + m) := fun obs =>
    (∀ j, U j obs) ∧ ∃ z, obs (none,z) ∧ test (fun j => z.2 (s j i))
  refine ⟨L, out, ?_⟩
  intro n hn P M
  rw [hφ n hn P M]
  let split := fun (X : Fin L → Set (Pixel n)) (j : Fin b) (x : Fin a) => X (e (j,x))
  have equiv (X : Fin L → Set (Pixel n)) :
      check c (L+m) n P (Fin.append X M) out ↔
      (∀ j, check c (a+m) n P (Fin.append (split X j) M) (R j)) ∧
      ∀ p : Pixel n, test (fun j => p ∈ split X j i) := by
    have hj (j : Fin b) (p : Pixel n) := hU j n P (Fin.append X M) (Adj n) p
    have left (j : Fin b) : Fin.append X M ∘ s j = split X j := by
      funext x
      simp [s, split]
    have right : Fin.append X M ∘ Fin.natAdd L = M := by
      funext x
      simp
    simp only [left, right] at hj
    constructor
    · intro h
      refine ⟨fun j p => (hj j p).mpr ((h p).1 j), ?_⟩
      intro p
      obtain ⟨z, ⟨q, hq, hz⟩, good⟩ := (h p).2
      change p = q at hq
      subst q
      change (P p, fun x => p ∈ Fin.append X M x) = z at hz
      subst z
      simpa only [s, Fin.append_left, split] using good
    · rintro ⟨h,good⟩ p
      refine ⟨fun j => (hj j p).mp (h j p), (P p, fun x => p ∈ Fin.append X M x),
        ⟨p, rfl, rfl⟩, ?_⟩
      simpa only [s, Fin.append_left, split] using good p
  have readout (X : Fin L → Set (Pixel n))
      (ok : ∀ j, check c (a+m) n P (Fin.append (split X j) M) (R j)) (p : Pixel n) :
      (fun j => p ∈ split X j i) = (fun j => count n P M (f j) (t j)) := by
    funext j
    exact propext ((hR j n hn P M).2 _ (ok j) p)
  constructor
  · intro yes
    choose A hA using fun j => (hR j n hn P M).1
    let X := fun x : Fin L => A (e.symm x).1 (e.symm x).2
    have ok : ∀ j, check c (a+m) n P (Fin.append (split X j) M) (R j) := by
      intro j
      have eq : split X j = A j := by funext x; simp [split, X]
      rw [eq]
      exact hA j
    refine ⟨X, (equiv X).mpr ⟨ok, fun p => ?_⟩⟩
    rw [readout X ok p]
    exact yes
  · rintro ⟨X,hX⟩
    obtain ⟨ok,good⟩ := (equiv X).mp hX
    let p : Pixel n := (⟨0,hn⟩,⟨0,hn⟩)
    specialize good p
    rw [readout X ok p] at good
    exact good

end OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1_H1_R1
