import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R3

/-!
The five coordinates give the sizes of the classes of a pentagon. For each pair
of neighborhood profiles bounded by these sizes, the proof finds one of five
phases meeting the cut bound. It uses coordinatewise monotonicity to certify
a whole box at once. An internal node bisects one coordinate; a leaf supplies
a phase which works throughout its box. The kernel checks the tree for each
positive size vector up to rotation and reflection. Zero classes are handled
separately.
-/

namespace PairBoxes
abbrev Row := Fin 5 → ℕ
abbrev Grid := Bool → Fin 5 → ℕ

def fee (r : Row) (i : Fin 5) : ℕ :=
  min (r i + r (i+1) + r (i+3)) (r (i+2) + r (i+4))

def phase (a : Row) (lo hi : Grid) (i : Fin 5) : Prop :=
  a i * a (i+1) + fee (hi false) i + fee (hi true) i ≤
    25 + max (lo false i * lo false (i+1)) (lo true i * lo true (i+1))

instance (a : Row) (lo hi : Grid) (i : Fin 5) : Decidable (phase a lo hi i) :=
  inferInstanceAs (Decidable (_ ≤ _))

def put (z : Grid) (b : Bool) (j : Fin 5) (v : ℕ) : Grid :=
  fun c i => if c = b ∧ i = j then v else z c i

lemma fee_mono {x y : Row} (h : x ≤ y) (i) : fee x i ≤ fee y i :=
  min_le_min (Nat.add_le_add (Nat.add_le_add (h i) (h (i+1))) (h (i+3)))
    (Nat.add_le_add (h (i+2)) (h (i+4)))

lemma leaf_sound {a : Row} {z l h : Grid} {i : Fin 5}
    (hl : l ≤ z) (hh : z ≤ h) (p : phase a l h i) : phase a z z i :=
  le_trans (Nat.add_le_add (Nat.add_le_add_left (fee_mono (hh false) i) _)
    (fee_mono (hh true) i)) (le_trans p (Nat.add_le_add_left (max_le_max
      (Nat.mul_le_mul (hl false i) (hl false (i+1)))
      (Nat.mul_le_mul (hl true i) (hl true (i+1)))) _))


structure PackedRow where
  x0 : ℕ
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
  x4 : ℕ

def read (r : PackedRow) (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => r.x0 | 1 => r.x1 | 2 => r.x2 | 3 => r.x3 | _ => r.x4

def pack (r : Row) : PackedRow := ⟨r 0,r 1,r 2,r 3,r 4⟩

theorem read_pack (r : Row) : read (pack r) = r := by
  funext i
  fin_cases i <;> rfl

def setRow (r : PackedRow) (j : Fin 5) (v : ℕ) : PackedRow :=
  match j.val with
  | 0 => {r with x0 := v} | 1 => {r with x1 := v} | 2 => {r with x2 := v}
  | 3 => {r with x3 := v} | _ => {r with x4 := v}

abbrev PackedGrid := PackedRow × PackedRow

def peek (g : PackedGrid) (b : Bool) : Row := read (cond b g.2 g.1)

def setGrid (g : PackedGrid) (b : Bool) (j : Fin 5) (v : ℕ) : PackedGrid :=
  if b then (g.1, setRow g.2 j v) else (setRow g.1 j v, g.2)

theorem peek_set (g : PackedGrid) (b : Bool) (j : Fin 5) (v : ℕ) :
    peek (setGrid g b j v) = put (peek g) b j v := by
  funext c i
  cases b <;> cases c <;> fin_cases j <;> fin_cases i <;> rfl

def testPhase (a : PackedRow) (l h : PackedGrid) (i : Fin 5) : Bool :=
  match i.val with
  | 0 => decide (a.x0 * a.x1 + min (h.1.x0+h.1.x1+h.1.x3) (h.1.x2+h.1.x4) + min (h.2.x0+h.2.x1+h.2.x3) (h.2.x2+h.2.x4) ≤ 25 + max (l.1.x0 * l.1.x1) (l.2.x0 * l.2.x1))
  | 1 => decide (a.x1 * a.x2 + min (h.1.x1+h.1.x2+h.1.x4) (h.1.x3+h.1.x0) + min (h.2.x1+h.2.x2+h.2.x4) (h.2.x3+h.2.x0) ≤ 25 + max (l.1.x1 * l.1.x2) (l.2.x1 * l.2.x2))
  | 2 => decide (a.x2 * a.x3 + min (h.1.x2+h.1.x3+h.1.x0) (h.1.x4+h.1.x1) + min (h.2.x2+h.2.x3+h.2.x0) (h.2.x4+h.2.x1) ≤ 25 + max (l.1.x2 * l.1.x3) (l.2.x2 * l.2.x3))
  | 3 => decide (a.x3 * a.x4 + min (h.1.x3+h.1.x4+h.1.x1) (h.1.x0+h.1.x2) + min (h.2.x3+h.2.x4+h.2.x1) (h.2.x0+h.2.x2) ≤ 25 + max (l.1.x3 * l.1.x4) (l.2.x3 * l.2.x4))
  | _ => decide (a.x4 * a.x0 + min (h.1.x4+h.1.x0+h.1.x2) (h.1.x1+h.1.x3) + min (h.2.x4+h.2.x0+h.2.x2) (h.2.x1+h.2.x3) ≤ 25 + max (l.1.x4 * l.1.x0) (l.2.x4 * l.2.x0))

theorem testPhase_eq (a : PackedRow) (l h : PackedGrid) (i : Fin 5) :
    testPhase a l h i = true ↔ phase (read a) (peek l) (peek h) i := by
  fin_cases i <;> apply decide_eq_true_iff

/-- Read the low nibble first. A tag below ten selects one of the ten
coordinates. Tags ten through fourteen certify the corresponding phase. -/
def run : ℕ → ℕ → PackedRow → PackedGrid → PackedGrid → Option ℕ
  | 0, _, _, _, _ => none
  | fuel+1, code, a, l, h =>
    let tag := code % 16
    let tail := code / 16
    if tag < 10 then
      let b := decide (5 ≤ tag)
      let j : Fin 5 := ⟨tag % 5, Nat.mod_lt _ (by decide)⟩
      let mid := (peek l b j + peek h b j) / 2
      match run fuel tail a l (setGrid h b j mid) with
      | none => none
      | some r => run fuel r a (setGrid l b j (mid+1)) h
    else
      let i : Fin 5 := ⟨(tag-10)%5, Nat.mod_lt _ (by decide)⟩
      if testPhase a l h i then some tail else none

lemma run_sound (fuel code : ℕ) (a : PackedRow) (l h : PackedGrid) (z : Grid)
    (hl : peek l ≤ z) (hh : z ≤ peek h) {r : ℕ} (done : run fuel code a l h = some r) :
    ∃ i, phase (read a) z z i := by
  induction fuel generalizing code l h r with
  | zero => simp [run] at done
  | succ k ih =>
    simp only [run] at done
    split at done
    · let b := decide (5 ≤ code % 16)
      let j : Fin 5 := ⟨code%16%5,Nat.mod_lt _ (by decide)⟩
      let mid := (peek l b j+peek h b j)/2
      split at done
      · contradiction
      · rename_i rest left
        by_cases hx : z b j ≤ mid
        · apply ih _ _ _ hl _ left
          rw [peek_set]
          intro c i
          by_cases atpos : c = b ∧ i = j
          · obtain ⟨rfl,rfl⟩ := atpos
            simpa [put,b,j,mid] using hx
          · simpa [put,atpos,b,j] using hh c i
        · apply ih _ _ _ _ hh done
          rw [peek_set]
          intro c i
          by_cases atpos : c = b ∧ i = j
          · obtain ⟨rfl,rfl⟩ := atpos
            simpa [put,b,j,mid] using (Nat.succ_le_of_lt (Nat.lt_of_not_ge hx))
          · simpa [put,atpos,b,j] using hl c i
    · split at done
      · exact ⟨_, leaf_sound hl hh ((testPhase_eq ..).1 (by assumption))⟩
      · contradiction

def row (a b c d e : ℕ) : Row := ![a,b,c,d,e]

def zeros : PackedRow := ⟨0,0,0,0,0⟩

def valid (a : Row) (fuel code : ℕ) : Bool :=
  (run fuel code (pack a) (zeros,zeros) (pack a,pack a)).isSome
lemma valid_sound (a : Row) (fuel code : ℕ) (hv : valid a fuel code = true) :
    ∀ t u : Row, t ≤ a → u ≤ a → ∃ i,
      a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) +
        min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4)) ≤
      25 + max (t i*t (i+1)) (u i*u (i+1)) := by
  intro t u ht hu
  let z : Grid := fun b => cond b u t
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp hv

  have p := run_sound fuel code (pack a) (zeros,zeros) (pack a,pack a) z ?_ ?_ hr
  · simpa [read_pack,phase,fee,z] using p
  · intro b i
    cases b <;> fin_cases i <;> exact Nat.zero_le _
  · intro b
    cases b
    · simpa [peek,z,read_pack] using ht
    · simpa [peek,z,read_pack] using hu

end PairBoxes


namespace PairCoverage

abbrev Row := Fin 5 → ℕ

def Good (a : Row) : Prop :=
  ∀ t u : Row, t ≤ a → u ≤ a → ∃ i : Fin 5,
    a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) +
      min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4)) ≤
      25+max (t i*t (i+1)) (u i*u (i+1))

/-- If one class is empty, the corresponding phase has no ordinary losses.
Each of the two exceptional vertices costs at most half of 23. -/
theorem zero_good (a : Row) (mass : (∑ j,a j)=23) (zero : a 0=0) : Good a := by
  intro t u ht hu
  refine ⟨0,?_⟩
  change a 0*a 1+min (t 0+t 1+t 3) (t 2+t 4)+min (u 0+u 1+u 3) (u 2+u 4)
    ≤25+max (t 0*t 1) (u 0*u 1)
  rw [zero,zero_mul,zero_add]
  have bound (v : Row) (hv : v≤a) : min (v 0+v 1+v 3) (v 2+v 4) ≤ 11 := by
    have sum : v 0+v 1+v 2+v 3+v 4 ≤ a 0+a 1+a 2+a 3+a 4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hv 0) (hv 1))
        (hv 2)) (hv 3)) (hv 4)
    rw [Fin.sum_univ_five] at mass
    omega
  have smallT := bound t ht
  have smallU := bound u hu
  omega

theorem from_canonical
    (canonical : ∀ a : Row, 0<a 0 → (∀ j, a 0≤a j) → (∑ i,a i)=23 → Good a) :
    ∀ a t u : Row, (∑ j,a j)=23 → t≤a → u≤a → ∃ i : Fin 5,
      a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) +
        min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4)) ≤
        25+max (t i*t (i+1)) (u i*u (i+1)) := by
  intro a t u mass ht hu
  obtain ⟨r,_,least⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let b (i : Fin 5) := a (r+i)
  let v (i : Fin 5) := t (r+i)
  let w (i : Fin 5) := u (r+i)
  have massB : (∑ j,b j)=23 :=
    (Fintype.sum_equiv (Equiv.addLeft r) b a (fun _ => rfl)).trans mass
  have leastB (j : Fin 5) : b 0≤b j := by
    simpa [b] using least (r+j) (Finset.mem_univ _)
  have goodB : Good b := by
    by_cases z : b 0=0
    · exact zero_good b massB z
    · exact canonical b (by omega) leastB massB
  obtain ⟨i,phase⟩ := goodB v w (fun j => ht (r+j)) (fun j => hu (r+j))
  exact ⟨r+i,by simpa [b,v,w,add_assoc] using phase⟩

/-- The five class sizes with minimum equal to m, both orientations included. -/
def rowsByMinimum (m : ℕ) : List Row :=
  let r := 23-5*m
  (List.range (r+1)).flatMap fun b =>
    (List.range (r-b+1)).flatMap fun c =>
      (List.range (r-b-c+1)).map fun d =>
        ![m,m+b,m+c,m+d,m+(r-b-c-d)]

def canonicalRows : List Row :=
  (List.range 4).flatMap fun k => rowsByMinimum (k+1)

theorem canonical_mem (a : Row) (pos : 0<a 0) (least : ∀ i, a 0≤a i)
    (mass : (∑ i,a i)=23) : a ∈ canonicalRows := by
  rw [Fin.sum_univ_five] at mass
  have h1 := least 1
  have h2 := least 2
  have h3 := least 3
  have h4 := least 4
  let m := a 0
  let r := 23-5*m
  let b := a 1-m
  let c := a 2-m
  let d := a 3-m
  apply List.mem_flatMap.mpr
  refine ⟨m-1, List.mem_range.mpr (by dsimp [m]; omega), ?_⟩
  have back : m-1+1=m := by dsimp [m]; omega
  rw [back]
  apply List.mem_flatMap.mpr
  refine ⟨b, List.mem_range.mpr (by dsimp [b,r,m]; omega), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨c, List.mem_range.mpr (by dsimp [c,b,r,m]; omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨d, List.mem_range.mpr (by dsimp [d,c,b,r,m]; omega), ?_⟩
  change ![m,m+b,m+c,m+d,m+(r-b-c-d)]=a
  have hb : m+b=a 1 := by dsimp [m,b]; omega
  have hc : m+c=a 2 := by dsimp [m,c]; omega
  have hd : m+d=a 3 := by dsimp [m,d]; omega
  have he : m+(r-b-c-d)=a 4 := by dsimp [r,b,c,d,m]; omega
  rw [hb,hc,hd,he]
  funext i
  fin_cases i <;> rfl

theorem canonical_of_list (covered : ∀ a ∈ canonicalRows, Good a) :
    ∀ a : Row, 0<a 0 → (∀ j, a 0≤a j) → (∑ i,a i)=23 → Good a :=
  fun a pos least mass => covered a (canonical_mem a pos least mass)

end PairCoverage


namespace PairCoverage

def rev (a : Row) : Row := fun i => a (-i)

/-- Reflecting the pentagon reverses the two endpoints of the uncut class pair. -/
theorem good_of_rev (a : Row) (h : Good (rev a)) : Good a := by
  intro t u ht hu
  obtain ⟨i,phase⟩ := h (rev t) (rev u) (fun k => ht (-k)) (fun k => hu (-k))
  let j : Fin 5 := -(i+1)
  have eqs : -i=j+1 ∧ -(i+3)=j+3 ∧ -(i+2)=j+4 ∧ -(i+4)=j+2 := by
    fin_cases i <;> decide
  refine ⟨j,?_⟩
  dsimp only [rev] at phase
  rw [eqs.1,eqs.2.1,eqs.2.2.1,eqs.2.2.2] at phase
  change a (j+1)*a j + min (t (j+1)+t j+t (j+3)) (t (j+4)+t (j+2)) +
      min (u (j+1)+u j+u (j+3)) (u (j+4)+u (j+2)) ≤
      25+max (t (j+1)*t j) (u (j+1)*u j) at phase
  simpa only [Nat.mul_comm (a (j+1)),Nat.mul_comm (t (j+1)),Nat.mul_comm (u (j+1)),
    Nat.add_comm (t (j+1)) (t j),Nat.add_comm (u (j+1)) (u j),
    Nat.add_comm (t (j+4)) (t (j+2)),Nat.add_comm (u (j+4)) (u (j+2))] using phase

def orientedRows : List Row := canonicalRows.filter fun a => decide (a 1 ≤ a 4)

theorem canonical_of_oriented (covered : ∀ a ∈ orientedRows, Good a) :
    ∀ a : Row, 0<a 0 → (∀ j, a 0≤a j) → (∑ i,a i)=23 → Good a := by
  intro a pos least mass
  by_cases orient : a 1 ≤ a 4
  · exact covered a (List.mem_filter.mpr ⟨canonical_mem a pos least mass,
      decide_eq_true orient⟩)
  · apply good_of_rev a
    apply covered
    apply List.mem_filter.mpr
    have zero : rev a 0=a 0 := by simp [rev]
    refine ⟨canonical_mem _ (zero ▸ pos) (fun j => zero ▸ least (-j)) ?_,?_⟩
    · exact (Fintype.sum_equiv (Equiv.neg (Fin 5)) (rev a) a (fun _=>rfl)).trans mass
    · change decide (a 4 ≤ a 1) = true
      exact decide_eq_true (by omega)

end PairCoverage

namespace PairBoxes

def Covered (xs : List Row) : Prop := ∀ a ∈ xs, PairCoverage.Good a


def passes : List Row → List ℕ → Bool
  | [], [] => true
  | a::as, code::cs => valid a 48 code && passes as cs
  | _, _ => false

lemma covered_of_pass {xs : List Row} {codes : List ℕ} (ok : passes xs codes = true) : Covered xs := by
  induction xs generalizing codes with
  | nil => simp [Covered]
  | cons a xs ih =>
    cases codes with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨ha,hs⟩ := Bool.and_eq_true_iff.mp ok
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact valid_sound b 48 c ha
      · exact ih hs _ h

lemma append_covered {xs ys : List Row} (hx : Covered xs) (hy : Covered ys) :
    Covered (xs ++ ys) := by
  intro a ha
  rcases List.mem_append.mp ha with l | r
  · exact hx a l
  · exact hy a r

/-- Fix the minimum class size and the excess of its next class over that
minimum. Enumerate the remaining classes in order, keeping one orientation. -/
def groupRows (m b : ℕ) : List Row :=
  let r := 23-5*m
  ((List.range (r-b+1)).flatMap fun c =>
    (List.range (r-b-c+1)).map fun d =>
      row m (m+b) (m+c) (m+d) (m+(r-b-c-d))).filter (fun a => decide (a 1 ≤ a 4))

def group1_0 : List ℕ := [
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xb,
  0xb,
  0xb,
  0xb,
  0xb,
  0xb,
  0xb,
  0xb,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_0_sound : Covered (groupRows 1 0) :=
  covered_of_pass (codes := group1_0) (by decide +kernel)

def group1_1 : List ℕ := [
  0xc,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xb,
  0xb,
  0xb,
  0xb,
  0xb,
  0xb,
  0xb,
  0xb,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xe,
  0xa,
  0xe,
  0xd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_1_sound : Covered (groupRows 1 1) :=
  covered_of_pass (codes := group1_1) (by decide +kernel)

def group1_2 : List ℕ := [
  0xc,
  0xc,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xb,
  0xb,
  0xb,
  0xb,
  0xb,
  0xb,
  0xc,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xe,
  0xa,
  0xe,
  0xd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_2_sound : Covered (groupRows 1 2) :=
  covered_of_pass (codes := group1_2) (by decide +kernel)

def group1_3 : List ℕ := [
  0xc,
  0xc,
  0xc,
  0xa,
  0xa,
  0xb,
  0xb,
  0xa,
  0xb,
  0xa,
  0xa,
  0xb,
  0xb,
  0xc,
  0xa,
  0xa,
  0xa,
  0xa,
  0xb,
  0xb,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xc,
  0xa,
  0xa,
  0xa,
  0xa,
  0xea0a4,
  0xba2a1,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xea0a4,
  0xba2a1,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xea0a4,
  0xba2a1a2,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xea0a4,
  0xba2a1a2,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xab0e2e1e2,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xe,
  0xa,
  0xe,
  0xd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_3_sound : Covered (groupRows 1 3) :=
  covered_of_pass (codes := group1_3) (by decide +kernel)

def group1_4 : List ℕ := [
  0xc,
  0xc,
  0xc,
  0xc,
  0xb,
  0xb,
  0xa,
  0xa,
  0xb,
  0xa,
  0xa,
  0xc,
  0xa,
  0xa,
  0xa,
  0xb,
  0xb,
  0xa,
  0xa,
  0xa,
  0xa,
  0xc,
  0xa,
  0xa,
  0xa,
  0xbba22a1,
  0xba2a1,
  0xa,
  0xa,
  0xa,
  0xc,
  0xa,
  0xa,
  0xa,
  0xeea50a9a4,
  0xba2a1,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xeea50a9a4,
  0xdda94a8a9a3a4,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xbe1a1a2,
  0xbbe61e6e7e1e2,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xe,
  0xa,
  0xe,
  0xe]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_4_sound : Covered (groupRows 1 4) :=
  covered_of_pass (codes := group1_4) (by decide +kernel)

def group1_5 : List ℕ := [
  0xc,
  0xc,
  0xc,
  0xc,
  0xc,
  0xb,
  0xa,
  0xb,
  0xa,
  0xc,
  0xa,
  0xb,
  0xb,
  0xb,
  0xeb0a4,
  0xa,
  0xa,
  0xc,
  0xa,
  0xc,
  0xbac02a1,
  0xebba22a10a4,
  0xba2ea01a4,
  0xa,
  0xc,
  0xa,
  0xea0a4,
  0xecd2a30a4,
  0xbea01ba7a62a4,
  0xda4ea03a4,
  0xc,
  0xa,
  0xea0a4,
  0xbbe11de32a1a4,
  0xba2dede3031e3a4e1,
  0xa,
  0xa,
  0xe,
  0xbe1ae02e1,
  0xa,
  0xa,
  0xe,
  0xa,
  0xe,
  0xe]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_5_sound : Covered (groupRows 1 5) :=
  covered_of_pass (codes := group1_5) (by decide +kernel)

def group1_6 : List ℕ := [
  0xc,
  0xc,
  0xc,
  0xc,
  0xc,
  0xc,
  0xa,
  0xc,
  0xb,
  0xb,
  0xb,
  0xeb0a4,
  0xa,
  0xc,
  0xc,
  0xc,
  0xdec03a4,
  0xba2ea01a4,
  0xc,
  0xc,
  0xbac02a1,
  0xada9be280e1,
  0xc,
  0xac0a1,
  0xde3ae04e1,
  0xc,
  0xe,
  0xd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_6_sound : Covered (groupRows 1 6) :=
  covered_of_pass (codes := group1_6) (by decide +kernel)

def group1_7 : List ℕ := [
  0xc,
  0xc,
  0xc,
  0xc,
  0xc,
  0xc,
  0xb,
  0xb,
  0xc,
  0xc,
  0xc,
  0xc,
  0xc,
  0xc,
  0xc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_7_sound : Covered (groupRows 1 7) :=
  covered_of_pass (codes := group1_7) (by decide +kernel)

def group1_8 : List ℕ := [
  0xc,
  0xc,
  0xc,
  0xc,
  0xb,
  0xc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_8_sound : Covered (groupRows 1 8) :=
  covered_of_pass (codes := group1_8) (by decide +kernel)

def group1_9 : List ℕ := [
  0xc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_9_sound : Covered (groupRows 1 9) :=
  covered_of_pass (codes := group1_9) (by decide +kernel)

def group1_10 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_10_sound : Covered (groupRows 1 10) :=
  covered_of_pass (codes := group1_10) (by decide +kernel)

def group1_11 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_11_sound : Covered (groupRows 1 11) :=
  covered_of_pass (codes := group1_11) (by decide +kernel)

def group1_12 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_12_sound : Covered (groupRows 1 12) :=
  covered_of_pass (codes := group1_12) (by decide +kernel)

def group1_13 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_13_sound : Covered (groupRows 1 13) :=
  covered_of_pass (codes := group1_13) (by decide +kernel)

def group1_14 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_14_sound : Covered (groupRows 1 14) :=
  covered_of_pass (codes := group1_14) (by decide +kernel)

def group1_15 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_15_sound : Covered (groupRows 1 15) :=
  covered_of_pass (codes := group1_15) (by decide +kernel)

def group1_16 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_16_sound : Covered (groupRows 1 16) :=
  covered_of_pass (codes := group1_16) (by decide +kernel)

def group1_17 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_17_sound : Covered (groupRows 1 17) :=
  covered_of_pass (codes := group1_17) (by decide +kernel)

def group1_18 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group1_18_sound : Covered (groupRows 1 18) :=
  covered_of_pass (codes := group1_18) (by decide +kernel)

def group2_0 : List ℕ := [
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xb,
  0xb,
  0xa,
  0xa,
  0xb,
  0xb,
  0xb,
  0xb,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xb,
  0xeb0a4a4,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xea0a4,
  0xbba11a2,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xea0a4,
  0xda4a3a4a3,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xea0a4,
  0xca2a3a2a3,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xba1a2,
  0xeea00a4,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xba1a2,
  0xbe1a2a2,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_0_sound : Covered (groupRows 2 0) :=
  covered_of_pass (codes := group2_0) (by decide +kernel)

def group2_1 : List ℕ := [
  0xc,
  0xa,
  0xa,
  0xb,
  0xb,
  0xb,
  0xca2b3b3,
  0xa,
  0xa,
  0xa,
  0xb,
  0xb,
  0xa,
  0xa,
  0xa,
  0xb,
  0xb,
  0xae1ae6b50a9a4,
  0xbca2a31a2a3,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xea0a4,
  0xebba77a60a4,
  0xbbea06a71ba6a72a4,
  0xca2ba13a2a3,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xea0a4,
  0xeba6a70a4,
  0xcdda442ba13a2a4a3,
  0xbca31a2a2a3,
  0xa,
  0xa,
  0xa,
  0xa,
  0xa,
  0xea0a4,
  0xaaa11ba6a70,
  0xecdda442ba130a4a2a3,
  0xcba13a2a2a3,
  0xa,
  0xa,
  0xa,
  0xa,
  0xaa0a1,
  0xeea44eea55a90,
  0xeeeda30a455ca3a29a2a3,
  0xeed0a40a4a3,
  0xa,
  0xa,
  0xa,
  0xaa0a1,
  0xbe1e1a2,
  0xaab0e10e1e2,
  0xa,
  0xa,
  0xa,
  0xe,
  0xe,
  0xa,
  0xa,
  0xa,
  0xe,
  0xa,
  0xa,
  0xe,
  0xa,
  0xe,
  0xd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_1_sound : Covered (groupRows 2 1) :=
  covered_of_pass (codes := group2_1) (by decide +kernel)

def group2_2 : List ℕ := [
  0xc,
  0xc,
  0xb,
  0xb,
  0xb,
  0xaae11b0a4,
  0xbbc11a2b3,
  0xa,
  0xa,
  0xa,
  0xc,
  0xb,
  0xb,
  0xab0eb5a91,
  0xae1bdc41d2eb5a930ba7a64b3,
  0xdca2a24bba22eaa0a1013eb03a4,
  0xbcb3c6a31a2a7a2,
  0xa,
  0xa,
  0xa,
  0xaa0a1,
  0xaaa11aaa55a60,
  0xbbea9aba25a6522ea9aa6ea0a4551,
  0xbabbba66a7202ebbea066aa0a1701ba7a64,
  0xbdba7c64eba103a31bca7a86a7a82a4,
  0xeed5ea030a4a9a4,
  0xa,
  0xa,
  0xaa0a1,
  0xaaa11aaa55a60,
  0xebea9ad0a4a352ba6a710ba6a74,
  0xedbba7ea0613ba13eba65a7a920ea9ab5a65a74,
  0xcdda442eab0ea0103ba13a4a2,
  0xeda4ea030a4,
  0xa,
  0xaa0a1,
  0xaaa11aaa55a60,
  0xedeba6a703ea030ab0cba6a73a31a24,
  0xedabd7b3da475ecd2ba130a264be6a730ea9bba77a7a654,
  0xeea99dca24aab00ae5e613ba135a2,
  0xa,
  0xaa0a1,
  0xaaa11aaa55a60,
  0xaae11aaaba10a2a155be1a1a260,
  0xaae66bce31eed00ea5a942de425e3,
  0xa,
  0xaa0a1,
  0xaaaa05a60e1,
  0xabe1ae020e1,
  0xa,
  0xe,
  0xe,
  0xa,
  0xe,
  0xe]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_2_sound : Covered (groupRows 2 2) :=
  covered_of_pass (codes := group2_2) (by decide +kernel)

def group2_3 : List ℕ := [
  0xc,
  0xc,
  0xc,
  0xb,
  0xcdb3a42b3,
  0xdeb03bc1a24a4b3,
  0xeda4b30a4,
  0xa,
  0xc,
  0xb,
  0xcccc272b8b3,
  0xdeedb85bc6a790b83eb03ebba77a65a94,
  0xbeebae6dc45a315a90bca86a741ed5ca7a79bba77a68a92,
  0xae1ebcd2bea013a31da9ea58250a9a4,
  0xda4ba2ea013a4,
  0xc,
  0xbacc8c702aaa55a61,
  0xbabdca79abaa525a68202baada85a957aa1a061,
  0xbabccba288a86aebda9ea58250a9702becea080c4a86edaa0a130ca24a371,
  0xaae6baae6dbd28ba285025ab0a290dca24cbce868be68eea00a473ba7e631,
  0xae1edee4ebda8a8650a74bab0a22a1350a9a4,
  0xbc2a1,
  0xabdca79da3a4820aaa55a61,
  0xeaeca8a7414aaaa66bda9da3a48755aeea55ca8a790a160,
  0xeddbbe11a2e1eaea969dbad57ba2a1635043eba7ea56a9030eddbaba656a68a79ea585bca31a2a294,
  0xae1ddbdc9a9e81ae1ddda99e84a902da4243eee9ebda820e155ea0930ebc6da97a7ea585a94,
  0xabbc720a6a1,
  0xaaa1abda3a425a600aaa55a61,
  0xea4aaae666aaa11dbc6ab58ca86a79bda3a428050abbe665da97e8e61,
  0xea4bbdbc6e6a74ea4bbbe66a71e603be1312aaa6adbe730a455ae0620adc9be68e8ae575e61,
  0xaaaa050a6a1,
  0xaaadbaa51a24a3050e6e1,
  0xea4abaa1adbe7e7950e81ded0e33e4250e6e1,
  0xdcda424e3,
  0xbe1de3ae042e1,
  0xe]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_3_sound : Covered (groupRows 2 3) :=
  covered_of_pass (codes := group2_3) (by decide +kernel)

def group2_4 : List ℕ := [
  0xc,
  0xc,
  0xc,
  0xaeac141b0,
  0xcdda94a9a42b8b3,
  0xeddb83b8b30a9a4,
  0xc,
  0xc,
  0xcccc7c822ccc77cb3c283,
  0xbccec4cc3023bba7e6131ccc78bba668deda959a9dca24c38a472,
  0xae1bdcddda99a9c8424eba1031eee4ddb8305a920ebdca79a865a7a94,
  0xc,
  0xcccc8c733ccc88cc2c372,
  0xccc32bced5a97ab0e1813ccc8da977edbbe66ccc22ec03730eea55a9482,
  0xabedad09bdabcd7e8203a4285bcae086a7920ab5cedde330dc9c948e8e36eeed0ca24e355eea00a4971,
  0xcbba613c7c2,
  0xcccdc92c832ddea58a942aae11bcc7e86da9bc2e18703,
  0xedabeb06dbedcb8a7302e1375dcea079e8630ed5cabba220bc6c617a7a29aaab0ce31a255aae00e1684,
  0xccd22ccd77abac020e183,
  0xea4dbcbbbe66e6c7131ade4024aaa1bbd7205e630adbce86e795e8e61,
  0xabbd72d7d20e6e1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_4_sound : Covered (groupRows 2 4) :=
  covered_of_pass (codes := group2_4) (by decide +kernel)

def group2_5 : List ℕ := [
  0xc,
  0xc,
  0xc,
  0xcccc272c8c3,
  0xc,
  0xc,
  0xcccc7c822ccc77cc3c283,
  0xc,
  0xcccc8c733ccc88cc2c372,
  0xcccc383c7c2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_5_sound : Covered (groupRows 2 5) :=
  covered_of_pass (codes := group2_5) (by decide +kernel)

def group2_6 : List ℕ := [
  0xc,
  0xc,
  0xc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_6_sound : Covered (groupRows 2 6) :=
  covered_of_pass (codes := group2_6) (by decide +kernel)

def group2_7 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_7_sound : Covered (groupRows 2 7) :=
  covered_of_pass (codes := group2_7) (by decide +kernel)

def group2_8 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_8_sound : Covered (groupRows 2 8) :=
  covered_of_pass (codes := group2_8) (by decide +kernel)

def group2_9 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_9_sound : Covered (groupRows 2 9) :=
  covered_of_pass (codes := group2_9) (by decide +kernel)

def group2_10 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_10_sound : Covered (groupRows 2 10) :=
  covered_of_pass (codes := group2_10) (by decide +kernel)

def group2_11 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_11_sound : Covered (groupRows 2 11) :=
  covered_of_pass (codes := group2_11) (by decide +kernel)

def group2_12 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_12_sound : Covered (groupRows 2 12) :=
  covered_of_pass (codes := group2_12) (by decide +kernel)

def group2_13 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group2_13_sound : Covered (groupRows 2 13) :=
  covered_of_pass (codes := group2_13) (by decide +kernel)

def group3_0 : List ℕ := [
  0xb,
  0xb,
  0xb,
  0xba2eeb5a90ab141b5b0,
  0xdae1b03bcba686a74b8a4b3,
  0xab0cca7b82ba131a7a2,
  0xa,
  0xa,
  0xa,
  0xb,
  0xaaa6a51b0,
  0xbba22aab55aea91a561ab5ab0a160,
  0xbceb5b5bba77ea561a93ba7ba1631ae1ddeb53b53b30ba7ea9a564a9a42,
  0xab0dc4eae10ba103ca24ba131ab5aaa55ca86a86a72,
  0xaab00ceda30ca243ea031a2a4,
  0xa,
  0xa,
  0xaa1a0,
  0xaaa6a51aa6a50,
  0xbabaaa66ba25202ae6aaa15a0a65aa1a091,
  0xbba22b0ba7eea0a496bea0a465ae1a0a471aae66a9ba6a752,
  0xdae1d0cca224a24ae1ba7eba1a256a903eaa0a103eda85a9a9a84,
  0xaae11dbca31da423ba130a4a2,
  0xa,
  0xaa1a0,
  0xaaa6a51aa6a50,
  0xae1a4aaaa505aaa06a560aaaa51a05eae1a44a061,
  0xeea44e1ea9bba1a275eba1a256ab0a1a290aab55a7ea5a964,
  0xae1cd2bab01ea013da42ea030ae6aaa66da85a85a94,
  0xae1dda9e84ea030a9a4,
  0xaa1a0,
  0xaaa5a60aa5a61,
  0xeaeaaa55ea46414ab5aaa06a1a56aa0a170,
  0xedbe6e6eea99ba650a73ea9ea0530ab0ccbe63e63e31ea9ba7a652a7a24,
  0xced0a42abae575e63a7e3a2,
  0xaa0a1,
  0xaaa5a60aa5a61,
  0xeea44aae66aba70a650ae6ae1a051,
  0xea4bbe6a71ae020e6e1,
  0xaa0a1,
  0xaaa5a60e1,
  0xe,
  0xe,
  0xe,
  0xe]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group3_0_sound : Covered (groupRows 3 0) :=
  covered_of_pass (codes := group3_0) (by decide +kernel)

def group3_1 : List ℕ := [
  0xb,
  0xccdb8da4972b3b8b3,
  0xae1aecdb3796db35b50db30cda97acab121b084b8b3,
  0xbabdda94b8a9a42b302ba7eeba7ce3cdea9872e8659acab67eb0a48696ccd7d72ced0e97eb08b03b8cb24b351,
  0xabaddb83a9b8b30a420ab5ccab5ec4edcb8950c9678beba65ca2b39686eed5d50ecd2c85ca29a24a9ea03a471,
  0xbc1bceda4586da47a72da42edb85beba101a293a9a4,
  0xeeda9db3850a4a9a4,
  0xcc3ccb88ccc8cc27272aab5aa161b03,
  0xbbdc4c4eab5a65ba19311bbadeb0b03da8a94577ade3e31cdda397db3b380aaa66a5462,
  0xbcbbabac5757ec4ea9ba150613bebd7ab58a8ba165a9131bcbae1dbc63c30a468bebba2a1606a486ae1daae66b5a930ae6daa5a685ab0ddea033ea031a4a29a94da9ea58a9a9472,
  0xbcbc1babbea4ca307157eb0eeddc4450c91c4623bedb8dbc6a791eb585aa1a09131bcae1bec9cba685608ebeea9aa659a5608dca79a9a846ded0d0da9ba7ea56844ae1ae6ddb88b8503a9a472,
  0xabaae6bdda99ba28250a9a420ab5ceaac669ebda3caa6a58460ba6458cbbe163e3ea5a9286dc4ae1ab0aa1a0103da42ea03a471,
  0xdae1deee9ed055a9403eeee9ed0b855ba2a1903bcea586a7a9a74,
  0xbaa0dcca779aaa5a60802aaaaa11a055aaa00aaa66a5161,
  0xbbadc4c4bda9a8a91357ec4aea5aa1913eba15ca39061bae1dc9c9bda4a36806ed0ae13ddeaa0a158a9307aaa55aa6a5642,
  0xedb3a2de310e3bdebace36a91dcda47aa68429dbbba11da426453bcaa5ea068a8636ddae6bba11d25a933abdea5820a1a9370ab5cceaaa66cd7a855bbc11ca72a2987aaa66a586ab0dcba13ed5a929ebca31581a2a974,
  0xeaaedb30e75e6e8e314dbc1dbc1ae6da49d5d72bbce8e8ebba615a906aa0a171332debda8a8654a9a724bebdeea508a865bca7ba282a196bba2aa012a1730cbbcbce868be68ea4a07113cdaba20bc6a7197eba658a9a72ca7ba68a724,
  0xaae5e61dabd75eb5ab09ecd2de8a9e830163beda90a9e813ed5ee08a920ae6daae66cd7ba6858ba685bcea9a586a79a74,
  0xbaa0aa5a6dca79aa5a68002aaaaa11a055aaa00aaa66a5161,
  0xab0b0eaccaa68a7369ecd20bc6c74aaa6aa151ba10351de3d0edca79aaa55ea06803ada8ba795aaa66a5642,
  0xcecd20d0c9d72c4be1a4b0ebceeca24a0586dded5ea0ca2499875ab5ccce3886ea0a479baabca31557e6813bbce86e8aaa11a0713aeacaeca7967aa68696dc9bedda44ba630a468ba685ae1ae6ddea08350a9a472,
  0xbabed5adca74a7092b8b302dc4ccdced5a97ab5e68a7422dc9ab5e68ed0ed5a947e833abe75e631ae1dbcaeb05e68e86ed0a4a3730eda85a942,
  0xaa0abbad0725aaaa66a5060aaaaa11a055aaa00aaa66a5161,
  0xebdc41ead69d52d2aaae666ae1ba6da370530eaeca2ce8a73969bcaae11ba1031cdca797da97aa5a682aa5a6254,
  0xeea5a94bedb85ad5ed06acb3ba7e6a720492dabe60e6a742ab5aa07e630ea9beea99cb8de9757de975dcae6e579e86e81,
  0xaa0aaae666baa06bd2750aaae11aa505e61,
  0xbea4baaa6ab055e6102aaaa6ab0d755de3e4602dcae579e8e6e81,
  0xaabe6bd2750e1e6e1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group3_1_sound : Covered (groupRows 3 1) :=
  covered_of_pass (codes := group3_1) (by decide +kernel)

def group3_2 : List ℕ := [
  0xcc2c3,
  0xcc2cccb888dcc28da4972cccb33cc727b83,
  0xbcdc4bac57ec0633c41dbec0ae18cb806daaadbe735e611dddb838b80a9473bab5ca866deab0b158a97a942cd7eba2ae619b5b08caab00ea0a4179b83,
  0xddba2b0cabc752c6c91aae6be7e651ddbceb086ae6d5a97340243ab0ac5c61ae6dbc6a79bba77a685a924ba2bececb84846eedae1a49b85a9471bc6dae6b58bba22a197b803,
  0xaede3abe75ce2644e31dace2bc19ea926dbbbdac547c611ddda949a92b8354aba7eb966dcba2a179b85b830ed5cab0bc618a7a29ebba22cb2b3158a94,
  0xbcc3eaac669ccc8c73531ccccc22c388ccc33ccc77c8272,
  0xbde3ba74ea46a4cdda4caca707397bdaaa66aa6ba2554cbeb5c968ba7ec96c5732802bcecbea4684bccda422ca836086ea9e6cc8d7cd2eab5a603cc8c7485ced0d0a42aaa11a03971,
  0xdeebbae16a72a9be6de37104dbbabc1571bebc151c96ddbcbeed99a5686aeca296d57432403bba7e6bbc6dacda3a470a997beaaec9609dab04b3528202eedbc6ae1d079eb085bcbe686a79013ded5abebd2520ae6cdccd2ed4d037875198babcacda8a925a42baaec41b0573757ebcbe131a2568ab0cab0bce86ea4a07131ab5cae6a9a586a7294,
  0xdcbaab5cb360b82cacb3ed0752c9c613daae6de351ddbdc9c9be686ed5a97430324cbc1ab03bc6ac57c613ae6dcda97a79bab0b1a77a685a924ab0b0abcbbae06286aeba296bdadeb58b808a925702cb8dc9c96be68eedde99bae1be707e6855ea0a49713,
  0xbbbdc4ccd77c7b8c93ab0b03212dce3c5c94c4eaec4ec9069aa0b0cc7da97eec44a081531edde8ae1930dde8ac69ccc88c7530cd7d7ca79abac0c175aa6a56842,
  0xbc1bed07d7e6e1d02d2ba2e1e1cd7ab5c69beab5bcaa5da3682a16068deddbbdac0322ea513858abddae6da3538a920a19703cbe1ed52d57d7d2ae6e6ab0ceab0caa0da8131531abddae1da8083a475a6258abbcab5cb363110ccab5ce368aaa11a0731abbc66ab585caaa66a586a7294,
  0xed0cd2d2abdea492e8a9a21e1bbc6c61bcd2cbe1836ddaeaecc29696bd7be16d2d053472aecacd26296d57aeeac69d896d5d72034ae1e1ae6a9bdbee9bddbde37832e1578abde32e15975dcba1da9279ebed5cda3a47920e18bede40e32e18603ab0a2bbaeecaab063996bccdc9b88da973b81b35120ccabcbccab58368cb386cd2a9c875edcdc9295c9e8632eaae669cdc9b8e68de97ea4b0e18531aeea996bc6ad0a9bc6d7a917da97abba77a65a68524,
  0xdbc1ed02d23eea9bbcb8d7d7d22da9ea08175ebeda85eda85c9c292aa6a510603bbedab085cbaaab06b5013921ec5c9dced5a979abced4a0375e6831dac0c1aed56d5a9a279aabaea41d0755aaa66a56824,
  0xbcdeed5cd290d73cecd2ab0853c6c942beea9ba254bbdbc6c6da979ab5e68120231cdc4ed02dc9ec58c942ea9bcbe68e86ded0d4e88e975e631ed0d0edcddea09379eade369dbebad57d707e635803cd7bc6c69da97aabba66dea4da808a9755ae0e16842,
  0xeaba2eda85ca3911a24beca3dc46ae639bdddbec518c944bbbe616e63d7251ede8ad699bcde3e486d75d720ab5ced0dc947e8e36adde33cd3d2457e61]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group3_2_sound : Covered (groupRows 3 2) :=
  covered_of_pass (codes := group3_2) (by decide +kernel)

def group3_3 : List ℕ := [
  0xcc2c3,
  0xcc2cddca2947cccc88c7282ccccc33c277ccc22ccc88c7383,
  0xade3ba24a40bbc6dded5a9a9a44ac6bc25397bdbac57bac57e6e464cc8c732820ddbacd257edcccd28d7230643be7e6aeba7c696cdeba1c2097b8503ace2e3cba78a7c6c496ccdcbc13a2977ccc88c78541,
  0xbcc3cc8c7eac69cc8c75331ccccc22c388ccc33ccc77c8272,
  0xdc4b3b3ddae13a4cc3b3decdaec5042bc2358208acc3dbacd2ce8406da4742babbac57257ccc22bc2363092cd2d2ebceb0ce8686eaaec9669dddec088eba1dc320935703cdcaaec9c966cedde390c475797eaeae69e6ac6c6969bccec4bc1be620886ccc77cc8c7875841,
  0xeba2de31e10ddc9bbab5e6e6e11ec9dc35268dbdec58dec58a9a191cc7c823730bbdecb358abcccb37b8320912da8a9eade8c969cbade4c3068d7502eca3a2cde87e8c9c169ccbcdc42e3688ccc77c87514]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group3_3_sound : Covered (groupRows 3 3) :=
  covered_of_pass (codes := group3_3) (by decide +kernel)

def group3_4 : List ℕ := [
  0xcc3c2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group3_4_sound : Covered (groupRows 3 4) :=
  covered_of_pass (codes := group3_4) (by decide +kernel)

def group3_5 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group3_5_sound : Covered (groupRows 3 5) :=
  covered_of_pass (codes := group3_5) (by decide +kernel)

def group3_6 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group3_6_sound : Covered (groupRows 3 6) :=
  covered_of_pass (codes := group3_6) (by decide +kernel)

def group3_7 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group3_7_sound : Covered (groupRows 3 7) :=
  covered_of_pass (codes := group3_7) (by decide +kernel)

def group3_8 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group3_8_sound : Covered (groupRows 3 8) :=
  covered_of_pass (codes := group3_8) (by decide +kernel)

def group4_0 : List ℕ := [
  0xbed0c4c4baeec4cca7b83096bcceb0dca79437cb3815131babdbdeb08ae19ab5073da9aab0c1584757eaececcd72ae1347ae18014aacdadc9197eab158c9114cbbceb5dc3ca8498668dcd79edb85cdbc1ea52429eb5b538cda42ccc22cb7b83397062,
  0xbadb3b3bdca79a86a72a9a4bbbc66ed5d5adab6b530a497beaadea94669dab0452b382002badb3cb24b3dcb3c14c4aed0d0adb85a9452abeadea4914da907b853757cd2eed0bc1eacccda477ba7ed068269ddcbdbe181c9d2d074b8352403cae6cddcca72997bba22bb1b21a485ccbcba6868a72924ecaedeed4db80585caca717917aeeec99ab154184edcd7b88b85ceb0cb848aaa11aa0a10790361,
  0xabda4a4adeb58b96b50b8b3aaae66cd7d7bdba6a742b385acbbdcb83668dba2370a490220abda4ea03a4dea4e13e3bcd2d2bda97b8370bacbdcb3813db825a974575ed0ccd2ae1cbeeedb355ab5cd269068ddeadac191e8d0d253a9470324ebc6eddeeb50885aab00aa1a01b397eeaeab6969b50803cebcdccd3da92797ebeb515815bccce88ba173193cded5a99a97eca2ea939bbb11bb2b12582461,
  0xadc4b3b3aeddb3bbe6a72485abbda4cbe68326ba2709020aeacacda47ed08ea9462ce8eea4b0973696dedbdbbc61ed0236ed07403eebcecb8086dea097b8003baabda9cb2be7387557cbc68dca79bcab0de91318da9a927bce31bbb11ba6a72286451,
  0xeeedb3b3a2de3e31404bbddc441d2ecd75c9beecc2d2ceacea0869839badb302ba61506836ddebbeed0511d2ae6ae1b05858aabdbcea9b586a7a93200aaa11aa0a1019370eaabe20e169bdc96d7bcbecc7d7cbc7ab53ba16385131aabdbcea4b031a2a48755aaa66aa5a656285cbbccbbcccba183861386aab00caea0ca341a031713cbaab55caea5ca896a58668aacce8311ddbebbea01651830a9a4a7a2a9a47294,
  0xeba2a2eeadbae173540e6e8e314cd2d2bbc11dade8e8abc1696bcd2cb8b8bebddc9ea58460c9613aecd246d5d071542dade8e8adac6a7d84696bdcacd71d07eed5d90846d75423baabae1dba7b580bba22a197557bebadeab058025acbbea4cedbdb3239b580268baba2027092eeebbdba1861d2d7ea0855ab5bc1c2eeea99a5086a7901630ccaba2b00acb8b8acad5c8a92575ecdadb80c19bbc6c71835c96132ab0eded5bc6ed5799beeba24b0ebba66dcbeda847a0a6387515185abc6aa07b80cbab5ce3668ecaa13a24a071913aae66dcaad00bdc9617da979abbdaa58a9775aa5a6685cca77baecaa68a796aa5a6568a7924,
  0xaeca2a2acbe68e75e61e8e3aaab55dc9c9ecea5a924e386adeecde83558cea4391a271441aeca2ba13a2cba2b03b3edc4c4eca79e8391eadecde3803ce846a792696bc1ddc4ab0debbbce366ae6dc457158ccbacad070b8c1c463a7291342bed5bccbbe61886aae11aa0a10e379bbabae5757e61813dbedcddc3ca74979bebe606806edddb88ea093073dcbc6a77a79bda4ba737eee00ee4e04684250,
  0xbbbce3e3a4cb3b30212eeccd220c4bdc96d7ebbdd4c4dbadba1857837eace314ea50615835ccbeebbc1600c4ab5ab0e16868aaecedba7e685a9a73411aaa00aa1a0107391baaeb41b057ecd75c9edebdd9c9ded9ae63ea05386030aaecedba2e130a4a28966aaa55aa6a565486deeddeedddea083850385aae11daba1da320a130903deaae66daba6da875a68558aaddb8300ccebeeba10560831a7a2a9a4a7a29472,
  0xeace3e3ecda97a85a94a7a2eeed55bc6c6acae5e631a279ebaacba72557cae1264e384114eace3de42e3cde3d02d2abc1c1ace86a7264aebacba2702ca719e863969dc4bbc1ed0badddca299ea9bc158457ccdeceb080d7c4c192e8364213dab5dccdda94779eea44ee0e40a286ddedea5858a94742bdabcbbc2ce81686dada909709abbbd77ae062082bcdc9e88e86dbe1de828aaa00aa1a01971350,
  0xecb3a2a2edcca2aad5e61379eaace3bad57215ae1648414edebebce36dc47de8351bd7dde3a4862585cdcacaab50dc4125dc46342ddabdba7475cde486a7442aeeace8ba1ad6276996bab57cbe68abea4cd80207ce8e816abd20aaa00ae5e61175390]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group4_0_sound : Covered (groupRows 4 0) :=
  covered_of_pass (codes := group4_0) (by decide +kernel)

def group4_1 : List ℕ := [
  0xdddeb0b0c1ed0d02434bbeea442e1dae68a9bddaa1e1adcadc3579509bceb031bc72837507eedbbdde3822e1cd7cd2b38585ccbebadc9b857c6c90133ccc22cc3c2329063dccbd13d279bea97e6babdaa6e6aba6cb80bc27058202ccbebadc4b302c1c45688ccc77cc8c787158abbaabbaaabc250572057ccb33acdc3ac042c302620abccb88acdc8ac597c85775ccaad5022eebdbbdc32782503c9c4c6c1c9c46194,
  0xcbbbdc4c4adb8a90b03121b8cdcde8e8bad57034c9c62c413bab02b0b8ebc6ddeed0d45997beeedbc14b300cbecdb8351345185abea4b0aebead5070c4c8bee5e9735175ccbbe618beebea0100cced5bc197e8341736913ddda9ea48a9ea4ebd705e61ddbceed5d9086aecd296d5734034eea44e1babdb8ea97a9dddb88edbe7adb3509b80935757ced5ae1cccd72cab6db95737097eeba7eccc33dc32969bbeee44db3022ecb8db3701508603aae6bc6d7bba7a6ebd7ad06bda4bd7ab58e602b3850285acbcbbee0e426868aaabbda4ba237255bcab5ce868da4ba2372607090cbcbeebea5655cced0bc642e3896868aadcaccc88da97579bbcccb3bc71331bda9ac58727855ecd7eced0cab5a6242eaedb841db8053585ccab0cced5ca797e83133cca77eeeea99dae1cd2b303500cbab5c668a7482967142,
  0xaeeeba2a2dbe6d73e31404e6ababc6c6edb85312a7a90a241ede30e3e6cea9bbccb3b28775ecccbea42e133aecabe6184128468decd2e3dcecdb8353a2a6ecc8c7518458aaeec946eccecd3433aacb8ea475c6124519741bbbd7cd26d7cd2ceb538c94bbeaccb8b7369dcab079b8512312ccd22c4edebe6cd75d7bbbe66cbec5dbe1837e63718585acb8dc4aaab50ade9be78515375cced5caaa11ba10797eeccc22be1300cae6be1534836931ddc9ea9b5eed5d9ceb5db39ebd2eb5de86c930e1683068daeaeecc3c209696dddeebd2ed015088eade8ac696bd2ed0150935373aeaeccecd8988aacb3ea920c1679696ddbadaaa66bd75857eeaaae1ea54114ebd7da86505688cab5cacb3ade8d9020cdcbe624be6381868aade3aacb8ad575c61411aad55ccccd77bdc4ab0e131833aede8a996d5260795420]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group4_1_sound : Covered (groupRows 4 1) :=
  covered_of_pass (codes := group4_1) (by decide +kernel)

def group4_2 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group4_2_sound : Covered (groupRows 4 2) :=
  covered_of_pass (codes := group4_2) (by decide +kernel)

def group4_3 : List ℕ := [
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem group4_3_sound : Covered (groupRows 4 3) :=
  covered_of_pass (codes := group4_3) (by decide +kernel)

theorem all_good : Covered PairCoverage.orientedRows := by
  intro a ha
  obtain ⟨hin, orient⟩ := List.mem_filter.mp ha
  obtain ⟨k,hk,hr⟩ := List.mem_flatMap.mp hin
  obtain ⟨b,hb,hc⟩ := List.mem_flatMap.mp hr
  have hm : a ∈ groupRows (k+1) b := List.mem_filter.mpr ⟨hc,orient⟩
  have hk' : k < 4 := List.mem_range.mp hk
  have hb' : b < 23 - 5 * (k+1) + 1 := List.mem_range.mp hb
  have good : Covered (groupRows (k+1) b) := by
    interval_cases k
    · norm_num at hb'
      interval_cases b
      · exact group1_0_sound
      · exact group1_1_sound
      · exact group1_2_sound
      · exact group1_3_sound
      · exact group1_4_sound
      · exact group1_5_sound
      · exact group1_6_sound
      · exact group1_7_sound
      · exact group1_8_sound
      · exact group1_9_sound
      · exact group1_10_sound
      · exact group1_11_sound
      · exact group1_12_sound
      · exact group1_13_sound
      · exact group1_14_sound
      · exact group1_15_sound
      · exact group1_16_sound
      · exact group1_17_sound
      · exact group1_18_sound
    · norm_num at hb'
      interval_cases b
      · exact group2_0_sound
      · exact group2_1_sound
      · exact group2_2_sound
      · exact group2_3_sound
      · exact group2_4_sound
      · exact group2_5_sound
      · exact group2_6_sound
      · exact group2_7_sound
      · exact group2_8_sound
      · exact group2_9_sound
      · exact group2_10_sound
      · exact group2_11_sound
      · exact group2_12_sound
      · exact group2_13_sound
    · norm_num at hb'
      interval_cases b
      · exact group3_0_sound
      · exact group3_1_sound
      · exact group3_2_sound
      · exact group3_3_sound
      · exact group3_4_sound
      · exact group3_5_sound
      · exact group3_6_sound
      · exact group3_7_sound
      · exact group3_8_sound
    · norm_num at hb'
      interval_cases b
      · exact group4_0_sound
      · exact group4_1_sound
      · exact group4_2_sound
      · exact group4_3_sound
  exact good a hm

theorem pair_arithmetic : ∀ a t u : Fin 5 → ℕ, (∑ j, a j)=23 → t≤a → u≤a → ∃ i,
      a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) +
        min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4))
        ≤ 25 + max (t i*t (i+1)) (u i*u (i+1)) :=
  PairCoverage.from_canonical (PairCoverage.canonical_of_oriented all_good)

end PairBoxes

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3.H1 := PairBoxes.pair_arithmetic
