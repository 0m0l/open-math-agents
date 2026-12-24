import OMAReductions.R_mo_515077_R1

open scoped MatrixGroups
open Function
namespace SmallBalls

abbrev Quad (n : ℕ) := ZMod n × ZMod n × ZMod n × ZMod n

def actS {n : ℕ} (x : Quad n) : Quad n :=
  let (a,b,c,d) := x
  (-c,-d,a,b)

def actSi {n : ℕ} (x : Quad n) : Quad n :=
  let (a,b,c,d) := x
  (c,d,-a,-b)

def actT {n : ℕ} (x : Quad n) : Quad n :=
  let (a,b,c,d) := x
  (a+c,b+d,c,d)

def actTi {n : ℕ} (x : Quad n) : Quad n :=
  let (a,b,c,d) := x
  (a-c,b-d,c,d)

def qStep {n : ℕ} (U : Finset (Quad n)) : Finset (Quad n) :=
  U ∪ U.image actS ∪ U.image actSi ∪ U.image actT ∪ U.image actTi

def qBall (n d : ℕ) : Finset (Quad n) :=
  qStep^[d] {(1,0,0,1)}

def counts (n : ℕ) : List ℕ :=
  (([[1,2,2,1], [1,4,9,10], [1,4,10,14,11,6,2],
      [1,4,11,18,22,20,20,16,6,2], [1,4,11,19,26,31,30,18,4]] : List (List ℕ))[n-2]?).getD []

abbrev QOK (n : ℕ) : Prop :=
  qBall n 10 = qBall n 9 ∧ ∀ d : Fin 9,
    ((qBall n ((d : ℕ) + 1)) \ (qBall n d)).card = (counts n)[(d : ℕ) + 1]?.getD 0

variable {n : ℕ}

-- 0から5までの各成分を8進4桁の整数に対応させる。
def key (x : Quad n) : ℕ :=
  x.1.val + 8 * x.2.1.val + 64 * x.2.2.1.val + 512 * x.2.2.2.val

theorem key_inj [NeZero n] (hn : n ≤ 6) : Injective (key (n := n)) := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he
  have ha := a.val_lt
  have hb := b.val_lt
  have hc := c.val_lt
  have hev := e.val_lt
  have hf := f.val_lt
  have hg := g.val_lt
  simp only [key] at he
  simp only [Prod.mk.injEq, ← (ZMod.val_injective n).eq_iff]
  have ha' : a.val = e.val := by omega
  have hb' : b.val = f.val := by omega
  have hc' : c.val = g.val := by omega
  exact ⟨ha', hb', hc', by omega⟩

def keep (x : Quad n) (r : ℕ × List (Quad n)) : ℕ × List (Quad n) :=
  if r.1.testBit (key x) then r else (r.1 ||| 2 ^ key x, x :: r.2)

-- リストの重複を取り除き、すでに含まれる成分をビットで記録する。
def pack (l : List (Quad n)) := l.foldr keep (0, [])

def grow (l : List (Quad n)) :=
  (pack (l ++ l.map actS ++ l.map actSi ++ l.map actT ++ l.map actTi)).2

def layers (n d : ℕ) : List (Quad n) := grow^[d] [(1,0,0,1)]

abbrev sizesOK (n : ℕ) : Prop :=
  (layers n 10).length = (layers n 9).length ∧ ∀ d : Fin 9,
    (layers n (d.val + 1)).length - (layers n d).length = (counts n)[d.val + 1]?.getD 0

theorem pack_ok [NeZero n] (hn : n ≤ 6) (l : List (Quad n)) :
    (∀ x, (pack l).1.testBit (key x) = true ↔ x ∈ l) ∧
    (∀ x, x ∈ (pack l).2 ↔ x ∈ l) ∧ (pack l).2.Nodup := by
  induction l with
  | nil => simp [pack]
  | cons x l ih =>
    obtain ⟨bits, mem, nd⟩ := ih
    change (∀ y, (keep x (pack l)).1.testBit (key y) = true ↔ y ∈ x :: l) ∧
      (∀ y, y ∈ (keep x (pack l)).2 ↔ y ∈ x :: l) ∧ (keep x (pack l)).2.Nodup
    by_cases hx : x ∈ l
    · rw [keep, if_pos ((bits x).mpr hx)]
      refine ⟨fun y => ?_, fun y => ?_, nd⟩
      · rw [bits, List.mem_cons]; grind
      · rw [mem, List.mem_cons]; grind
    · rw [keep, if_neg (mt (bits x).mp hx)]
      refine ⟨fun y => ?_, fun y => ?_, ?_⟩
      · simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, bits,
          decide_eq_true_eq, (key_inj hn).eq_iff, List.mem_cons]
        exact or_comm.trans (or_congr eq_comm Iff.rfl)
      · simp only [List.mem_cons, mem]
      · exact List.nodup_cons.mpr ⟨mt (mem x).mp hx, nd⟩

theorem layer_ok [NeZero n] (hn : n ≤ 6) (d : ℕ) :
    (layers n d).toFinset = qBall n d ∧ (layers n d).Nodup := by
  induction d with
  | zero => simp [layers, qBall]
  | succ d ih =>
    rw [show layers n (d+1) = grow (layers n d) from Function.iterate_succ_apply' _ _ _,
        show qBall n (d+1) = qStep (qBall n d) from Function.iterate_succ_apply' _ _ _,
        ← ih.1]
    unfold grow
    refine ⟨?_, (pack_ok hn _).2.2⟩
    ext x
    rw [List.mem_toFinset, (pack_ok hn _).2.1]
    simp only [List.mem_append, List.mem_map, qStep, Finset.mem_union, Finset.mem_image,
      List.mem_toFinset]

theorem qBall_mono (n d : ℕ) : qBall n d ⊆ qBall n (d+1) := by
  rw [show qBall n (d+1) = qStep (qBall n d) from Function.iterate_succ_apply' _ _ _]
  intro x hx
  simp [qStep, hx]

theorem toQOK (hn : 2 ≤ n) (hm : n ≤ 6) (hs : sizesOK n) : QOK n := by
  have : NeZero n := ⟨by omega⟩
  have sz (d : ℕ) : (qBall n d).card = (layers n d).length := by
    rw [← (layer_ok hm d).1, List.toFinset_card_of_nodup (layer_ok hm d).2]
  constructor
  · exact (Finset.eq_of_subset_of_card_le (qBall_mono n 9) (by rw [sz, sz, hs.1])).symm
  · intro d
    rw [Finset.card_sdiff_of_subset (qBall_mono n _), sz, sz]
    exact hs.2 d

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem finite_counts : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → QOK n := by
  intro n hn hm
  apply toQOK hn hm
  interval_cases n <;> decide +kernel

private def matQuad {n : ℕ} (x : SL(2, ZMod n)) : Quad n :=
  (x 0 0, x 0 1, x 1 0, x 1 1)

private theorem matQuad_injective (n : ℕ) : Injective (@matQuad n) := by
  intro x y h
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst h
  · exact congrArg (Prod.fst ∘ Prod.snd) h
  · exact congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h
  · exact congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h

private def sGen (n : ℕ) : SL(2, ZMod n) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) ModularGroup.S

private def tGen (n : ℕ) : SL(2, ZMod n) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) ModularGroup.T

private theorem matQuad_one (n : ℕ) : matQuad (1 : SL(2, ZMod n)) = (1,0,0,1) := by
  simp [matQuad]

private theorem matQuad_s {n : ℕ} (x : SL(2, ZMod n)) :
    matQuad (sGen n * x) = actS (matQuad x) := by
  simp [matQuad, actS, sGen,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.mul_apply, Fin.sum_univ_two]

private theorem matQuad_si {n : ℕ} (x : SL(2, ZMod n)) :
    matQuad ((sGen n)⁻¹ * x) = actSi (matQuad x) := by
  simp [matQuad, actSi, sGen, ← map_inv,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]

private theorem matQuad_t {n : ℕ} (x : SL(2, ZMod n)) :
    matQuad (tGen n * x) = actT (matQuad x) := by
  simp [matQuad, actT, tGen,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.mul_apply, Fin.sum_univ_two]

private theorem matQuad_ti {n : ℕ} (x : SL(2, ZMod n)) :
    matQuad ((tGen n)⁻¹ * x) = actTi (matQuad x) := by
  simp [matQuad, actTi, tGen, ← map_inv,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]


private def matStep (n : ℕ) (U : Finset (SL(2, ZMod n))) : Finset (SL(2, ZMod n)) :=
  U ∪ ({sGen n, (sGen n)⁻¹, tGen n, (tGen n)⁻¹} : Finset (SL(2, ZMod n))).biUnion
    (fun a => U.image (a * ·))

private def matBall (n d : ℕ) : Finset (SL(2, ZMod n)) :=
  (matStep n)^[d] {1}

private theorem matQuad_step (n : ℕ) (U : Finset (SL(2, ZMod n))) :
    (matStep n U).image matQuad = qStep (U.image matQuad) := by
  simp only [matStep, qStep, Finset.biUnion_insert, Finset.singleton_biUnion,
    Finset.image_union, Finset.image_image, Function.comp_def,
    matQuad_s, matQuad_si, matQuad_t, matQuad_ti, Finset.union_assoc]

private theorem matQuad_ball (n d : ℕ) :
    (matBall n d).image matQuad = qBall n d := by
  induction d with
  | zero => simp [matBall, qBall, matQuad_one]
  | succ d ih =>
    simp only [matBall, qBall, Function.iterate_succ_apply'] at ih ⊢
    rw [matQuad_step, ih]

theorem bridge (h : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → QOK n) : OMA.R_mo_515077_R1.H1 := by
  intro n hn hn'
  change matBall n 10 = matBall n 9 ∧ ∀ d : Fin 9,
    ((matBall n ((d : ℕ) + 1)) \ matBall n d).card = (counts n)[(d : ℕ) + 1]?.getD 0
  obtain ⟨heq, hcard⟩ := h n hn hn'
  constructor
  · apply Finset.image_injective (matQuad_injective n)
    simpa only [matQuad_ball] using heq
  · intro d
    rw [← Finset.card_image_of_injective _ (matQuad_injective n),
      Finset.image_sdiff _ _ (matQuad_injective n), matQuad_ball, matQuad_ball]
    exact hcard d

end SmallBalls

theorem OMA.solution : OMA.R_mo_515077_R1.H1 :=
  SmallBalls.bridge SmallBalls.finite_counts
