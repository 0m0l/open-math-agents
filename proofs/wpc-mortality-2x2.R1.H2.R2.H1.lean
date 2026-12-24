import OMAReductions.R_wpc_mortality_2x2_R1_H2_R2

/-!
# Reduced mortal lists of `2 × 2` integer matrices are recursively enumerable

A list `L` is accepted when a search over `n : ℕ` finds a decoded word `dec n : List ℕ` such
that the product of the matrices `L[i % L.length]` along the word is zero, together with the
two decidable side conditions (no nilpotent entry, at least one singular entry).

Mathlib has no primitive recursive integer arithmetic, so the file first shows that integer
addition and multiplication are primitive recursive. An integer `z` is split into two naturals
`pos z - neg z` read off from its code, and a difference of naturals is encoded back.
-/

namespace OMA.Mort

open OMA.S_wpc_mortality_2x2

/-! ### Integer arithmetic is primitive recursive -/

/-- The code of an integer, for the `Primcodable ℤ` instance. -/
def enc (z : ℤ) : ℕ := @Encodable.encode ℤ Primcodable.toEncodable z

theorem enc_ofNat (n : ℕ) : enc (Int.ofNat n) = 2 * n := rfl

theorem enc_negSucc (n : ℕ) : enc (Int.negSucc n) = 2 * n + 1 := rfl

theorem enc_primrec : Primrec enc := (Primrec.encode (α := ℤ)).of_eq (fun _ => rfl)

/-- Positive part read from the code. -/
def pos (z : ℤ) : ℕ := enc z / 2 * (1 - enc z % 2)

/-- Negative part read from the code. -/
def neg (z : ℤ) : ℕ := (enc z / 2 + 1) * (enc z % 2)

theorem pos_primrec : Primrec pos :=
  (Primrec.nat_mul.comp (Primrec.nat_div.comp enc_primrec (Primrec.const 2))
    (Primrec.nat_sub.comp (Primrec.const 1)
      (Primrec.nat_mod.comp enc_primrec (Primrec.const 2)))).of_eq (fun _ => rfl)

theorem neg_primrec : Primrec neg :=
  (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_div.comp enc_primrec (Primrec.const 2)) (Primrec.const 1))
    (Primrec.nat_mod.comp enc_primrec (Primrec.const 2))).of_eq (fun _ => rfl)

theorem pos_sub_neg (z : ℤ) : ((pos z : ℕ) : ℤ) - ((neg z : ℕ) : ℤ) = z := by
  cases z with
  | ofNat n =>
    have h1 : 2 * n / 2 = n := by omega
    have h2 : 2 * n % 2 = 0 := by omega
    simp only [pos, neg, enc_ofNat, h1, h2]
    simp
  | negSucc n =>
    have h1 : (2 * n + 1) / 2 = n := by omega
    have h2 : (2 * n + 1) % 2 = 1 := by omega
    simp only [pos, neg, enc_negSucc, h1, h2]
    simp [Int.negSucc_eq]

theorem enc_sub (p n : ℕ) :
    enc ((p : ℤ) - (n : ℤ)) = 2 * (p - n) + (2 * (n - p) - 1) := by
  by_cases h : n ≤ p
  · have e : (p : ℤ) - (n : ℤ) = Int.ofNat (p - n) := by
      simp only [Int.ofNat_eq_coe]
      omega
    rw [e, enc_ofNat]
    omega
  · have e : (p : ℤ) - (n : ℤ) = Int.negSucc (n - p - 1) := by
      rw [Int.negSucc_eq]
      omega
    rw [e, enc_negSucc]
    omega

theorem ofPair {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => ((f a : ℕ) : ℤ) - ((g a : ℕ) : ℤ)) := by
  refine Primrec.encode_iff.mp ?_
  have h : Primrec (fun a => 2 * (f a - g a) + (2 * (g a - f a) - 1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hf hg))
      (Primrec.nat_sub.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hg hf)) (Primrec.const 1))
  exact h.of_eq (fun a => (enc_sub (f a) (g a)).symm)

theorem int_mul {α : Type*} [Primcodable α] {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a * g a) := by
  have hp := ofPair
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (pos_primrec.comp hf) (pos_primrec.comp hg))
      (Primrec.nat_mul.comp (neg_primrec.comp hf) (neg_primrec.comp hg)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (pos_primrec.comp hf) (neg_primrec.comp hg))
      (Primrec.nat_mul.comp (neg_primrec.comp hf) (pos_primrec.comp hg)))
  refine hp.of_eq (fun a => ?_)
  have h1 := pos_sub_neg (f a)
  have h2 := pos_sub_neg (g a)
  push_cast
  linear_combination ((pos (g a) : ℤ) - (neg (g a) : ℤ)) * h1 + f a * h2

theorem int_add {α : Type*} [Primcodable α] {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a + g a) := by
  have hp := ofPair
    (Primrec.nat_add.comp (pos_primrec.comp hf) (pos_primrec.comp hg))
    (Primrec.nat_add.comp (neg_primrec.comp hf) (neg_primrec.comp hg))
  refine hp.of_eq (fun a => ?_)
  have h1 := pos_sub_neg (f a)
  have h2 := pos_sub_neg (g a)
  push_cast
  linear_combination h1 + h2

/-! ### Matrices as 4-tuples -/

/-- A `2 × 2` integer matrix as its four entries. -/
abbrev M := ℤ × ℤ × ℤ × ℤ

/-- The identity matrix. -/
def I4 : M := (1, 0, 0, 1)

/-- Matrix multiplication on entry tuples. -/
def tmul (x y : M) : M :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
    x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

theorem toMat_tmul (x y : M) : toMat (tmul x y) = toMat x * toMat y := by
  simp only [toMat, tmul, Matrix.mul_fin_two]

theorem toMat_one : toMat I4 = 1 := by
  first
    | (rw [Matrix.one_fin_two]; rfl)
    | simp [toMat, I4, Matrix.one_fin_two]

theorem toMat_zero : toMat ((0, 0, 0, 0) : M) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | simp [toMat]

theorem toMat_eq_zero (q : M) (h : toMat q = 0) : q = (0, 0, 0, 0) := by
  obtain ⟨a, b, c, d⟩ := q
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [toMat] at h00 h01 h10 h11
  exact Prod.ext h00 (Prod.ext h01 (Prod.ext h10 h11))

section Proj

variable {α : Type*} [Primcodable α]

theorem p1 {f : α → M} (hf : Primrec f) : Primrec (fun a => (f a).1) :=
  Primrec.fst.comp hf

theorem p2 {f : α → M} (hf : Primrec f) : Primrec (fun a => (f a).2.1) :=
  Primrec.fst.comp (Primrec.snd.comp hf)

theorem p3 {f : α → M} (hf : Primrec f) : Primrec (fun a => (f a).2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hf))

theorem p4 {f : α → M} (hf : Primrec f) : Primrec (fun a => (f a).2.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hf))

theorem tmul_primrec {f g : α → M} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => tmul (f a) (g a)) :=
  (Primrec.pair (int_add (int_mul (p1 hf) (p1 hg)) (int_mul (p2 hf) (p3 hg)))
    (Primrec.pair (int_add (int_mul (p1 hf) (p2 hg)) (int_mul (p2 hf) (p4 hg)))
      (Primrec.pair (int_add (int_mul (p3 hf) (p1 hg)) (int_mul (p4 hf) (p3 hg)))
        (int_add (int_mul (p3 hf) (p2 hg)) (int_mul (p4 hf) (p4 hg)))))).of_eq (fun _ => rfl)

end Proj

/-! ### The search predicate -/

/-- The matrix is singular. -/
abbrev SingP (q : M) : Prop := q.1 * q.2.2.2 = q.2.1 * q.2.2.1

/-- The matrix is singular with trace zero, which means nilpotent. -/
abbrev NilP (q : M) : Prop := q.1 * q.2.2.2 = q.2.1 * q.2.2.1 ∧ q.1 + q.2.2.2 = 0

theorem sing_pp : PrimrecPred SingP :=
  Primrec.eq.comp (int_mul (p1 Primrec.id) (p4 Primrec.id))
    (int_mul (p2 Primrec.id) (p3 Primrec.id))

theorem nil_pp : PrimrecPred NilP :=
  sing_pp.and (Primrec.eq.comp (int_add (p1 Primrec.id) (p4 Primrec.id)) (Primrec.const 0))

/-- Decode a natural number to a word of indices. -/
def dec (n : ℕ) : List ℕ :=
  (@Encodable.decode (List ℕ) Primcodable.toEncodable n).getD []

theorem dec_primrec : Primrec dec :=
  (Primrec.option_getD.comp (Primrec.decode (α := List ℕ)) (Primrec.const [])).of_eq
    (fun _ => rfl)

theorem dec_surj (w : List ℕ) : ∃ n, dec n = w := by
  refine ⟨@Encodable.encode (List ℕ) Primcodable.toEncodable w, ?_⟩
  unfold dec
  rw [Encodable.encodek]
  rfl

/-- The product of the matrices of `L` along the word `w`, indices taken modulo `L.length`. -/
def tprod (L : List M) (w : List ℕ) : M :=
  w.foldl (fun s i => tmul s (L.getD (i % L.length) I4)) I4

theorem foldl_spec (L : List M) (w : List ℕ) (s : M) :
    toMat (w.foldl (fun s i => tmul s (L.getD (i % L.length) I4)) s) =
      toMat s * (w.map (fun i => toMat (L.getD (i % L.length) I4))).prod := by
  induction w generalizing s with
  | nil => simp
  | cons i w ih =>
    rw [List.foldl_cons, ih, toMat_tmul, List.map_cons, List.prod_cons, mul_assoc]

theorem tprod_spec (L : List M) (w : List ℕ) :
    toMat (tprod L w) = (w.map (fun i => toMat (L.getD (i % L.length) I4))).prod := by
  unfold tprod
  rw [foldl_spec, toMat_one, one_mul]

theorem getD_get (L : List M) (k : ℕ) (h : k < L.length) : L.getD k I4 = L.get ⟨k, h⟩ := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem tprod_primrec :
    Primrec (fun x : List M × ℕ => tprod x.1 (dec x.2)) := by
  have hh : Primrec₂ (fun (x : List M × ℕ) (p : M × ℕ) =>
      tmul p.1 (x.1.getD (p.2 % x.1.length) I4)) := by
    unfold Primrec₂
    exact tmul_primrec (Primrec.fst.comp Primrec.snd)
      ((Primrec.list_getD I4).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))))
  exact (Primrec.list_foldl (dec_primrec.comp Primrec.snd) (Primrec.const I4) hh).of_eq
    (fun _ => rfl)

/-- The decidable check for the search index `n`. -/
def R (L : List M) (n : ℕ) : Prop :=
  (L.filter (fun q => decide (NilP q))).length = 0 ∧
  0 < (L.filter (fun q => decide (SingP q))).length ∧
  0 < (dec n).length ∧
  tprod L (dec n) = (0, 0, 0, 0)

theorem R_pp : PrimrecPred (fun x : List M × ℕ => R x.1 x.2) :=
  ((Primrec.eq.comp
      (Primrec.list_length.comp ((Primrec.listFilter nil_pp).comp Primrec.fst))
      (Primrec.const 0)).and
    ((Primrec.nat_lt.comp (Primrec.const 0)
        (Primrec.list_length.comp ((Primrec.listFilter sing_pp).comp Primrec.fst))).and
      ((Primrec.nat_lt.comp (Primrec.const 0)
          (Primrec.list_length.comp (dec_primrec.comp Primrec.snd))).and
        (Primrec.eq.comp tprod_primrec (Primrec.const (0, 0, 0, 0)))))).of_eq
    (fun _ => Iff.rfl)

/-! ### The search is sound and complete -/

theorem sound (L : List M) (n : ℕ) (h : R L n) :
    (∀ q ∈ L, ¬(q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 ∧ q.1 + q.2.2.2 = 0)) ∧
    (∃ q ∈ L, q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0) ∧ Mortal L := by
  unfold Mortal
  obtain ⟨hA, hB, hC, hD⟩ := h
  obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_length_pos hB
  rw [List.mem_filter] at hq₀
  have hq₀s : SingP q₀ := of_decide_eq_true hq₀.2
  have hpos : 0 < L.length := List.length_pos_of_mem hq₀.1
  refine ⟨?_, ⟨q₀, hq₀.1, sub_eq_zero.mpr hq₀s⟩, ?_⟩
  · intro q hq hnil
    have hmem : q ∈ L.filter (fun q => decide (NilP q)) :=
      List.mem_filter.mpr ⟨hq, decide_eq_true ⟨sub_eq_zero.mp hnil.1, hnil.2⟩⟩
    have hlen := List.length_pos_of_mem hmem
    omega
  · refine ⟨(dec n).map (fun i => (⟨i % L.length, Nat.mod_lt i hpos⟩ : Fin L.length)), ?_, ?_⟩
    · intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_map, List.length_nil] at hlen
      omega
    · have hspec := tprod_spec L (dec n)
      rw [hD, toMat_zero] at hspec
      have e : ((dec n).map (fun i => (⟨i % L.length, Nat.mod_lt i hpos⟩ : Fin L.length))).map
            (fun i => toMat (L.get i)) =
          (dec n).map (fun i => toMat (L.getD (i % L.length) I4)) := by
        rw [List.map_map]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply]
        rw [getD_get L (i % L.length) (Nat.mod_lt i hpos)]
      rw [e]
      exact hspec.symm

theorem complete (L : List M)
    (hA : ∀ q ∈ L, ¬(q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 ∧ q.1 + q.2.2.2 = 0))
    (hB : ∃ q ∈ L, q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0) (hM : Mortal L) :
    ∃ n, R L n := by
  unfold Mortal at hM
  obtain ⟨w, hw, hprod⟩ := hM
  obtain ⟨n, hn⟩ := dec_surj (w.map Fin.val)
  refine ⟨n, ?_, ?_, ?_, ?_⟩
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq hdec
    have hnil : NilP q := of_decide_eq_true hdec
    exact hA q hq ⟨sub_eq_zero.mpr hnil.1, hnil.2⟩
  · obtain ⟨q, hq, hs⟩ := hB
    exact List.length_pos_of_mem
      (List.mem_filter.mpr ⟨hq, decide_eq_true (sub_eq_zero.mp hs)⟩)
  · rw [hn, List.length_map]
    exact List.length_pos_iff.mpr hw
  · rw [hn]
    apply toMat_eq_zero
    rw [tprod_spec, List.map_map]
    have e : w.map ((fun i => toMat (L.getD (i % L.length) I4)) ∘ Fin.val) =
        w.map (fun i => toMat (L.get i)) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]
      rw [Nat.mod_eq_of_lt i.isLt, getD_get L i.val i.isLt]
    rw [e]
    exact hprod

end OMA.Mort

theorem OMA.solution : OMA.R_wpc_mortality_2x2_R1_H2_R2.H1 := by
  unfold OMA.R_wpc_mortality_2x2_R1_H2_R2.H1
  obtain ⟨hdec, hprim⟩ := OMA.Mort.R_pp
  have hcomp : Computable (fun x : List OMA.Mort.M × ℕ =>
      @decide (OMA.Mort.R x.1 x.2) (hdec x)) := hprim.to_comp
  have hp : Partrec₂ (fun (L : List OMA.Mort.M) (n : ℕ) =>
      (Part.some (@decide (OMA.Mort.R L n) (hdec (L, n))) : Part Bool)) := by
    unfold Partrec₂
    exact (Computable.partrec hcomp).of_eq (fun _ => rfl)
  refine (Partrec.rfind hp).dom_re.of_eq (fun L => ?_)
  constructor
  · intro hdom
    obtain ⟨n, hn, -⟩ := Nat.rfind_dom.mp hdom
    exact OMA.Mort.sound L n
      (@of_decide_eq_true (OMA.Mort.R L n) (hdec (L, n)) (Part.mem_some_iff.mp hn).symm)
  · rintro ⟨hA, hB, hM⟩
    obtain ⟨n, hn⟩ := OMA.Mort.complete L hA hB hM
    exact Nat.rfind_dom.mpr
      ⟨n, Part.mem_some_iff.mpr (@decide_eq_true (OMA.Mort.R L n) (hdec (L, n)) hn).symm,
        fun _ => trivial⟩
