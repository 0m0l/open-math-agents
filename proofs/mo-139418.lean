import OMAStatements.S_mo_139418
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_139418.Pf

open OMA.S_mo_139418

section paths
variable {Q : FinQuiver}

def nilP (v : Fin Q.numVerts) : QuiverPath Q := ⟨v, v, .nil v⟩

def arrP (a : Fin Q.numArrows) : QuiverPath Q := ⟨Q.src a, Q.tgt a, .cons a (.nil (Q.src a))⟩

theorem comp_nil {u v : Fin Q.numVerts} (p : QPath Q u v) : p.comp (.nil u) = p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [QPath.comp, ih]

theorem length_comp {u v w : Fin Q.numVerts} (p : QPath Q v w) (q : QPath Q u v) :
    (p.comp q).length = p.length + q.length := by
  induction p with
  | nil => simp [QPath.comp, QPath.length]
  | cons a p ih => simp only [QPath.comp, QPath.length, ih]; omega

theorem qp_cast {s t t' : Fin Q.numVerts} (h : t = t') (p : QPath Q s t) :
    (⟨s, t', h ▸ p⟩ : QuiverPath Q) = ⟨s, t, p⟩ := by subst h; rfl

theorem length_cast {s t t' : Fin Q.numVerts} (h : t = t') (p : QPath Q s t) :
    (h ▸ p).length = p.length := by subst h; rfl

theorem len0 (p : QuiverPath Q) (h : p.path.length = 0) : p = nilP p.src := by
  obtain ⟨s, t, path⟩ := p
  cases path with
  | nil => rfl
  | cons a q => simp [QPath.length] at h

theorem len1_aux {s z : Fin Q.numVerts} (q : QPath Q s z) (a : Fin Q.numArrows)
    (hz : z = Q.src a) (h : q.length = 0) :
    (⟨s, Q.tgt a, .cons a (hz ▸ q)⟩ : QuiverPath Q) = arrP a := by
  cases q with
  | nil => subst hz; rfl
  | cons b r => simp [QPath.length] at h

theorem len1 (p : QuiverPath Q) (h : p.path.length = 1) :
    ∃ a, p = arrP a := by
  obtain ⟨s, t, path⟩ := p
  cases path with
  | nil => simp [QPath.length] at h
  | cons a q =>
    exact ⟨a, len1_aux q a rfl (by simpa [QPath.length] using h)⟩

theorem nilP_inj : Function.Injective (nilP (Q := Q)) := by
  intro a b h; simp only [nilP, QuiverPath.mk.injEq] at h; exact h.1

def headA : QuiverPath Q → Option (Fin Q.numArrows)
  | ⟨_, _, .nil _⟩ => none
  | ⟨_, _, .cons a _⟩ => some a

def tailP : QuiverPath Q → QuiverPath Q
  | p@⟨_, _, .nil _⟩ => p
  | ⟨s, _, .cons a p⟩ => ⟨s, Q.src a, p⟩

theorem tail_mk (q : QuiverPath Q) (a : Fin Q.numArrows) (h : Q.src a = q.tgt) :
    tailP ⟨q.src, Q.tgt a, .cons a (h ▸ q.path)⟩ = q := by
  obtain ⟨s, t, r⟩ := q
  simp only at h
  subst h; rfl

theorem arrP_inj : Function.Injective (arrP (Q := Q)) := by
  intro a b h
  have := congrArg headA h
  simpa [arrP, headA] using this

theorem nilP_len (v : Fin Q.numVerts) : (nilP v).path.length = 0 := rfl
theorem arrP_len (a : Fin Q.numArrows) : (arrP a).path.length = 1 := rfl

theorem mem_pathsOfLength (l : Nat) (p : QuiverPath Q) :
    p ∈ pathsOfLength Q l ↔ p.path.length = l := by
  induction l generalizing p with
  | zero =>
    simp only [pathsOfLength, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨v, rfl⟩; rfl
    · intro h; exact ⟨p.src, (len0 p h).symm⟩
  | succ l ih =>
    simp only [pathsOfLength, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨q, hq, a, ha⟩
      split_ifs at ha with h
      simp only [Option.some.injEq] at ha
      subst ha
      simp only [QPath.length, length_cast, (ih q).1 hq]
    · intro h
      obtain ⟨s, t, path⟩ := p
      cases path with
      | nil => simp [QPath.length] at h
      | cons a r =>
        refine ⟨⟨s, Q.src a, r⟩, (ih _).2 (by simp [QPath.length] at h; exact h), a, ?_⟩
        simp

theorem nodup_pathsOfLength (l : Nat) : (pathsOfLength Q l).Nodup := by
  induction l with
  | zero =>
    simp only [pathsOfLength]
    exact (List.nodup_finRange _).map nilP_inj
  | succ l ih =>
    simp only [pathsOfLength]
    rw [List.nodup_flatMap]
    refine ⟨fun q _ => ?_, ?_⟩
    · apply List.Nodup.filterMap _ (List.nodup_finRange _)
      intro a a' b ha ha'
      split_ifs at ha ha' with h1 h2
      · simp only [Option.mem_def, Option.some.injEq] at ha ha'
        have := congrArg headA (ha.trans ha'.symm.symm.symm)
        simpa [headA] using this
      all_goals simp at ha ha'
    · refine List.Pairwise.imp ?_ (List.nodup_iff_pairwise_ne.1 ih)
      intro q q' hne
      rw [Function.onFun, List.disjoint_left]
      intro b hb hb'
      simp only [List.mem_filterMap, List.mem_finRange, true_and] at hb hb'
      obtain ⟨a, ha⟩ := hb
      obtain ⟨a', ha'⟩ := hb'
      split_ifs at ha ha' with h1 h2
      simp only [Option.some.injEq] at ha ha'
      apply hne
      have := congrArg tailP (ha.trans ha'.symm)
      rwa [tail_mk q a h1, tail_mk q' a' h2] at this

theorem mem_pathsLt (m : Nat) (p : QuiverPath Q) : p ∈ pathsLt Q m ↔ p.path.length < m := by
  simp [pathsLt, List.mem_flatMap, mem_pathsOfLength]

theorem nodup_pathsLt (m : Nat) : (pathsLt Q m).Nodup := by
  unfold pathsLt
  rw [List.nodup_flatMap]
  refine ⟨fun l _ => nodup_pathsOfLength l, ?_⟩
  refine List.Pairwise.imp ?_ (List.nodup_iff_pairwise_ne.1 (List.nodup_range))
  intro l l' hne
  rw [Function.onFun, List.disjoint_left]
  intro b hb hb'
  rw [mem_pathsOfLength] at hb hb'
  exact hne (hb.symm.trans hb')

theorem split_path : ∀ {u w : Fin Q.numVerts} (p : QPath Q u w) (m : Nat), m ≤ p.length →
    ∃ (v : Fin Q.numVerts) (p1 : QPath Q v w) (q : QPath Q u v), q.length = m ∧ p = p1.comp q
  | _, _, .nil v, m, h => ⟨v, .nil v, .nil v, by simp [QPath.length] at h ⊢; omega, rfl⟩
  | _, _, .cons a p, m, h => by
    by_cases hm : m = p.length + 1
    · exact ⟨_, .nil _, .cons a p, by simp [QPath.length, hm], rfl⟩
    · obtain ⟨v, p1, q, hq, e⟩ := split_path p m (by simp [QPath.length] at h; omega)
      exact ⟨v, .cons a p1, q, hq, by rw [e]; rfl⟩

end paths

section pm
variable {k : Type*} [Field k] {Q : FinQuiver}

theorem pathMul_single {u v w : Fin Q.numVerts} (p : QPath Q v w) (q : QPath Q u v) (c d : k) :
    pathMul (Finsupp.single (⟨v, w, p⟩ : QuiverPath Q) c) (Finsupp.single ⟨u, v, q⟩ d) =
      Finsupp.single ⟨u, w, p.comp q⟩ (c * d) := by
  unfold pathMul
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp
  · rw [Finsupp.sum_single_index] <;> simp

theorem sum_ite_single (P : QuiverPath Q → Prop) [DecidablePred P] (g : PathAlgebra k Q) :
    (g.sum fun q d => if P q then Finsupp.single q d else 0) = g.filter P := by
  rw [Finsupp.filter_eq_sum, Finset.sum_filter]; rfl

theorem mul_nil_left (w : Fin Q.numVerts) (g : PathAlgebra k Q) :
    pathMul (Finsupp.single (nilP w) (1 : k)) g = g.filter (fun q => q.tgt = w) := by
  unfold pathMul
  rw [Finsupp.sum_single_index]
  · rw [← sum_ite_single]
    congr 1; funext q d
    by_cases h : w = q.tgt
    · rw [dif_pos (show (nilP w).src = q.tgt from h), if_pos h.symm]
      obtain ⟨s, t, r⟩ := q
      simp only at h; subst h
      simp [nilP, QPath.comp]
    · rw [dif_neg (show ¬ (nilP w).src = q.tgt from h), if_neg (Ne.symm h)]
  · simp

theorem mul_nil_right (u : Fin Q.numVerts) (g : PathAlgebra k Q) :
    pathMul g (Finsupp.single (nilP u) (1 : k)) = g.filter (fun p => p.src = u) := by
  unfold pathMul
  rw [← sum_ite_single]
  congr 1; funext p c
  rw [Finsupp.sum_single_index]
  · by_cases h : p.src = u
    · rw [dif_pos (show p.src = (nilP u).tgt from h), if_pos h]
      obtain ⟨s, t, r⟩ := p
      simp only at h; subst h
      simp [nilP, comp_nil]
    · rw [dif_neg (show ¬ p.src = (nilP u).tgt from h), if_neg h]
  · simp

theorem pierce_eq (u w : Fin Q.numVerts) (f : PathAlgebra k Q) :
    pierceBlock u w f = f.filter (fun p => p.src = u ∧ p.tgt = w) := by
  unfold pierceBlock
  rw [show (⟨w, w, .nil w⟩ : QuiverPath Q) = nilP w from rfl,
    show (⟨u, u, .nil u⟩ : QuiverPath Q) = nilP u from rfl, mul_nil_right, mul_nil_left]
  ext p
  simp only [Finsupp.filter_apply]
  by_cases h1 : p.src = u <;> by_cases h2 : p.tgt = w <;> simp [h1, h2]

end pm

section ev
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat} (G : BasicGabrielDatum k A D)

theorem eval_left {u w : Fin G.Q.numVerts} (q : QPath G.Q u w) :
    G.e w * evalQPath G.e G.x q = evalQPath G.e G.x q := by
  induction q with
  | nil => simp only [evalQPath]; exact G.e_idem _
  | cons a p ih => simp only [evalQPath]; rw [← mul_assoc, G.x_left]

theorem eval_right {u w : Fin G.Q.numVerts} (q : QPath G.Q u w) :
    evalQPath G.e G.x q * G.e u = evalQPath G.e G.x q := by
  induction q with
  | nil => simp only [evalQPath]; exact G.e_idem _
  | cons a p ih => simp only [evalQPath]; rw [mul_assoc, ih]

theorem eval_comp {u v w : Fin G.Q.numVerts} (p : QPath G.Q v w) (q : QPath G.Q u v) :
    evalQPath G.e G.x (p.comp q) = evalQPath G.e G.x p * evalQPath G.e G.x q := by
  induction p with
  | nil => simp only [QPath.comp, evalQPath]; rw [eval_left]
  | cons a p ih => simp only [QPath.comp, evalQPath]; rw [ih, mul_assoc]

theorem eval_mul (p q : QuiverPath G.Q) :
    evalPath G.e G.x p * evalPath G.e G.x q =
      if h : p.src = q.tgt then evalPath G.e G.x ⟨q.src, p.tgt, p.path.comp (h ▸ q.path)⟩
      else 0 := by
  split_ifs with h
  · obtain ⟨s, t, r⟩ := p
    obtain ⟨s', t', r'⟩ := q
    simp only at h; subst h
    simp [evalPath, eval_comp]
  · unfold evalPath
    rw [← eval_right G p.path, ← eval_left G q.path, mul_assoc, ← mul_assoc (G.e _),
      G.e_orth _ _ h]
    simp

noncomputable def phiL : PathAlgebra k G.Q →ₗ[k] A :=
  Finsupp.linearCombination k (evalPath G.e G.x)

theorem phi_eq (f : PathAlgebra k G.Q) : evalPathAlg G.e G.x f = phiL G f := by
  rw [phiL, Finsupp.linearCombination_apply]; rfl

theorem phi_single (p : QuiverPath G.Q) (c : k) :
    phiL G (Finsupp.single p c) = c • evalPath G.e G.x p := by
  simp [phiL]

theorem phi_mul (f g : PathAlgebra k G.Q) :
    phiL G (pathMul f g) = phiL G f * phiL G g := by
  unfold pathMul
  rw [map_finsuppSum]
  simp only [map_finsuppSum]
  rw [phiL, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum_mul]
  apply Finsupp.sum_congr; intro p _
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr; intro q _
  rw [smul_mul_smul_comm, eval_mul]
  split_ifs with h
  · exact Finsupp.linearCombination_single _ _ _
  · simp

theorem phi_one : phiL G (pathOne k G.Q) = 1 := by
  unfold pathOne
  rw [map_list_sum, List.map_map, ← G.e_sum]
  congr 1
  apply List.map_congr_left
  intro v _
  simp [phi_single, evalPath, evalQPath]

end ev

section jp
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat} (G : BasicGabrielDatum k A D)

def Jp (l : Nat) : Submodule k A where
  carrier := {a | InIdealPow (k := k) G.J l a}
  zero_mem' := InIdealPow.zero l
  add_mem' := fun ha hb => InIdealPow.add ha hb
  smul_mem' := fun c _ ha => InIdealPow.smul c ha

theorem mem_Jp (l : Nat) (a : A) : a ∈ Jp G l ↔ InIdealPow (k := k) G.J l a := Iff.rfl

theorem J_of_pow {l : Nat} {a : A} (h : InIdealPow (k := k) G.J l a) (hl : 1 ≤ l) : G.J a := by
  induction h with
  | zero m => exact G.j_zero
  | add _ _ ih1 ih2 => exact G.j_add _ _ (ih1 hl) (ih2 hl)
  | smul c _ ih => exact G.j_smul c _ (ih hl)
  | base => omega
  | one h => exact h
  | mul ha _ _ => exact G.j_mul_right _ _ ha

theorem pow_left {l : Nat} {y : A} (h : InIdealPow (k := k) G.J l y) (c : A) :
    InIdealPow (k := k) G.J l (c * y) := by
  induction h with
  | zero m => rw [mul_zero]; exact InIdealPow.zero m
  | add _ _ ih1 ih2 => rw [mul_add]; exact InIdealPow.add ih1 ih2
  | smul d _ ih => rw [mul_smul_comm]; exact InIdealPow.smul d ih
  | base => exact InIdealPow.base
  | one h => exact InIdealPow.one (G.j_mul_left _ _ h)
  | mul ha _ _ => rw [← mul_assoc]; exact InIdealPow.mul (G.j_mul_left _ _ ha) ‹_›

theorem pow_succ_le {l : Nat} {x : A} (h : InIdealPow (k := k) G.J l x) :
    ∀ n, l = n + 1 → InIdealPow (k := k) G.J n x := by
  induction h with
  | zero m => intro n _; exact InIdealPow.zero n
  | add _ _ ih1 ih2 => intro n hn; exact InIdealPow.add (ih1 n hn) (ih2 n hn)
  | smul d _ ih => intro n hn; exact InIdealPow.smul d (ih n hn)
  | base => intro n hn; omega
  | one h => intro n hn; obtain rfl : n = 0 := by omega
             exact InIdealPow.base
  | @mul m' a' b' ha hb _ =>
    intro n hn
    have e : m' = n := by omega
    subst e
    exact pow_left G hb _

theorem pow_mono {l l' : Nat} (hl : l ≤ l') {x : A} (h : InIdealPow (k := k) G.J l' x) :
    InIdealPow (k := k) G.J l x := by
  induction l' with
  | zero => obtain rfl : l = 0 := by omega
            exact h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hl with h' | h'
    · rw [h']; exact h
    · exact ih (by omega) (pow_succ_le G h n rfl)

theorem pow_mul {a b : Nat} {x y : A} (hx : InIdealPow (k := k) G.J a x)
    (hy : InIdealPow (k := k) G.J b y) : InIdealPow (k := k) G.J (a + b) (x * y) := by
  induction hx with
  | zero m => rw [zero_mul]; exact InIdealPow.zero _
  | add _ _ ih1 ih2 => rw [add_mul]; exact InIdealPow.add ih1 ih2
  | smul d _ ih => rw [smul_mul_assoc]; exact InIdealPow.smul d ih
  | base => rw [zero_add]; exact pow_left G hy _
  | one h => rw [Nat.add_comm]; exact InIdealPow.mul h hy
  | @mul m' a' b' ha _ ih =>
    rw [mul_assoc, show m' + 1 + b = (m' + b) + 1 by omega]
    exact InIdealPow.mul ha ih

theorem eval_pow {u w : Fin G.Q.numVerts} (p : QPath G.Q u w) :
    InIdealPow (k := k) G.J p.length (evalQPath G.e G.x p) := by
  induction p with
  | nil => exact InIdealPow.base
  | cons a p ih => simp only [QPath.length, evalQPath]; exact InIdealPow.mul (G.x_mem_J a) ih

theorem pow_zero_of_ge {l : Nat} (hl : G.m ≤ l) {a : A} (h : InIdealPow (k := k) G.J l a) :
    a = 0 := G.j_nilpotent a (pow_mono G hl h)

theorem eval_zero_of_ge (p : QuiverPath G.Q) (h : G.m ≤ p.path.length) :
    evalPath G.e G.x p = 0 := pow_zero_of_ge G h (eval_pow G p.path)

def Vs (l : Nat) : Submodule k A :=
  Submodule.span k {a | ∃ p : QuiverPath G.Q, p.path.length = l ∧ a = evalPath G.e G.x p}

theorem eval_mem_Vs (p : QuiverPath G.Q) : evalPath G.e G.x p ∈ Vs G p.path.length :=
  Submodule.subset_span ⟨p, rfl, rfl⟩

theorem Vs_le_Jp (l : Nat) : Vs G l ≤ Jp G l := by
  rw [Vs, Submodule.span_le]
  rintro a ⟨p, rfl, rfl⟩
  exact eval_pow G p.path

theorem Vs_mul (a b : Nat) {y z : A} (hy : y ∈ Vs G a) (hz : z ∈ Vs G b) :
    y * z ∈ Vs G (a + b) := by
  have := Submodule.mul_mem_mul hy hz
  rw [Vs, Vs, Submodule.span_mul_span] at this
  refine (Submodule.span_le.2 ?_) this
  rintro c ⟨y', ⟨p, hp, rfl⟩, z', ⟨q, hq, rfl⟩, rfl⟩
  show evalPath G.e G.x p * evalPath G.e G.x q ∈ _
  rw [eval_mul]
  split_ifs with h
  · apply Submodule.subset_span
    refine ⟨_, ?_, rfl⟩
    simp only [length_comp, length_cast, hp, hq]
  · exact Submodule.zero_mem _

theorem evalPath_nilP (v : Fin G.Q.numVerts) : evalPath G.e G.x (nilP v) = G.e v := by
  simp [evalPath, nilP, evalQPath]

theorem evalPath_arrP (a : Fin G.Q.numArrows) : evalPath G.e G.x (arrP a) = G.x a := by
  simp only [evalPath, arrP, evalQPath]
  exact G.x_right a

theorem listsum_eq {M : Type*} [AddCommMonoid M] (n : Nat) (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm

theorem key0 : Jp G 0 ≤ Vs G 0 ⊔ Jp G 1 := by
  intro a _
  obtain ⟨c, j, hj, rfl⟩ := G.basic_span a
  apply Submodule.add_mem_sup
  · rw [listsum_eq]
    apply Submodule.sum_mem; intro i _
    apply Submodule.smul_mem
    rw [← evalPath_nilP]; exact eval_mem_Vs G (nilP i)
  · exact InIdealPow.one hj

theorem key1 : Jp G 1 ≤ Vs G 1 ⊔ Jp G 2 := by
  intro a ha
  obtain ⟨c, j2, hj2, rfl⟩ := G.x_span a (J_of_pow G ha le_rfl)
  apply Submodule.add_mem_sup
  · rw [listsum_eq]
    apply Submodule.sum_mem; intro i _
    apply Submodule.smul_mem
    rw [← evalPath_arrP]; exact eval_mem_Vs G (arrP i)
  · exact hj2

theorem keyS (l : Nat) (ih : Jp G (l + 1) ≤ Vs G (l + 1) ⊔ Jp G (l + 2)) :
    Jp G (l + 2) ≤ Vs G (l + 2) ⊔ Jp G (l + 3) := by
  intro a ha
  rw [mem_Jp] at ha
  generalize hn : l + 2 = n at ha
  induction ha with
  | zero m => exact Submodule.zero_mem _
  | add _ _ ih1 ih2 => exact Submodule.add_mem _ (ih1 hn) (ih2 hn)
  | smul c _ ih' => exact Submodule.smul_mem _ c (ih' hn)
  | base => omega
  | one h => omega
  | @mul m' y z hy hz _ =>
    obtain rfl : m' = l + 1 := by omega
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 (key1 G (InIdealPow.one hy))
    obtain ⟨z1, hz1, z2, hz2, rfl⟩ := Submodule.mem_sup.1 (ih hz)
    rw [add_mul, mul_add, mul_add]
    have hy1' := Vs_le_Jp G 1 hy1
    have hz1' := Vs_le_Jp G _ hz1
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
    · apply Submodule.mem_sup_left
      have := Vs_mul G 1 (l + 1) hy1 hz1
      rwa [show 1 + (l + 1) = l + 2 by omega] at this
    · apply Submodule.mem_sup_right
      have := pow_mul G hy1' hz2
      rw [mem_Jp]; exact pow_mono G (by omega) this
    · apply Submodule.mem_sup_right
      have := pow_mul G hy2 hz1'
      rw [mem_Jp]; exact pow_mono G (by omega) this
    · apply Submodule.mem_sup_right
      have := pow_mul G hy2 hz2
      rw [mem_Jp]; exact pow_mono G (by omega) this

theorem key (l : Nat) : Jp G l ≤ Vs G l ⊔ Jp G (l + 1) := by
  rcases l with _ | l
  · exact key0 G
  induction l with
  | zero => exact key1 G
  | succ l ih => exact keyS G l ih

def Us (l : Nat) : Submodule k A :=
  Submodule.span k {a | ∃ p : QuiverPath G.Q, l ≤ p.path.length ∧ p.path.length < G.m ∧
    a = evalPath G.e G.x p}

theorem Us_anti {l l' : Nat} (h : l ≤ l') : Us G l' ≤ Us G l := by
  apply Submodule.span_mono
  rintro a ⟨p, h1, h2, rfl⟩
  exact ⟨p, by omega, h2, rfl⟩

theorem Jp_le_Us : ∀ n l, G.m ≤ l + n → Jp G l ≤ Us G l := by
  intro n
  induction n with
  | zero =>
    intro l hl a ha
    rw [pow_zero_of_ge G (by omega) ha]; exact Submodule.zero_mem _
  | succ n ih =>
    intro l hl
    by_cases hlm : G.m ≤ l
    · intro a ha; rw [pow_zero_of_ge G hlm ha]; exact Submodule.zero_mem _
    refine (key G l).trans (sup_le ?_ ((ih (l + 1) (by omega)).trans (Us_anti G (by omega))))
    rw [Vs, Submodule.span_le]
    rintro a ⟨p, hp, rfl⟩
    exact Submodule.subset_span ⟨p, by omega, by omega, rfl⟩

theorem Us_top : Us G 0 = ⊤ := by
  rw [eq_top_iff]
  intro a _
  exact Jp_le_Us G G.m 0 (by omega) (InIdealPow.base)

end jp

section dd
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat} (G : BasicGabrielDatum k A D)

theorem phi_sum (f : PathAlgebra k G.Q) :
    phiL G f = ∑ p ∈ f.support, f p • evalPath G.e G.x p := by
  rw [phiL, Finsupp.linearCombination_apply]; rfl

theorem phi_Rm (f : PathAlgebra k G.Q) (hf : InArrowIdealPow G.m f) : phiL G f = 0 := by
  rw [phi_sum]
  apply Finset.sum_eq_zero
  intro p hp
  rw [eval_zero_of_ge G p (hf p (Finsupp.mem_support_iff.1 hp)), smul_zero]

def Trunc (m : Nat) : Submodule k (PathAlgebra k G.Q) where
  carrier := {f | InTruncated m f}
  zero_mem' := fun p h => absurd rfl h
  add_mem' := by
    intro f g hf hg p hp
    by_cases h : f p = 0
    · exact hg p (by simpa [h] using hp)
    · exact hf p h
  smul_mem' := by
    intro c f hf p hp
    exact hf p (by intro h; apply hp; simp [h])

theorem phi_surj (a : A) : ∃ f ∈ Trunc G G.m, phiL G f = a := by
  have h : a ∈ Us G 0 := by rw [Us_top]; trivial
  have hle : Us G 0 ≤ (Trunc G G.m).map (phiL G) := by
    rw [Us, Submodule.span_le]
    rintro a ⟨p, -, hp, rfl⟩
    refine ⟨Finsupp.single p 1, ?_, by rw [phi_single, one_smul]⟩
    intro q hq
    by_cases e : p = q
    · rw [← e]; exact hp
    · simp [Finsupp.single_apply, e] at hq
  obtain ⟨f, hf, rfl⟩ := hle h
  exact ⟨f, hf, rfl⟩

theorem decomp_unique (t1 t2 g1 g2 : PathAlgebra k G.Q) (h1 : InTruncated G.m t1)
    (h2 : InTruncated G.m t2) (h3 : InArrowIdealPow G.m g1) (h4 : InArrowIdealPow G.m g2)
    (e : t1 + g1 = t2 + g2) : t1 = t2 ∧ g1 = g2 := by
  have ht : t1 = t2 := by
    ext p
    have := congrArg (fun f => f p) e
    simp only [Finsupp.add_apply] at this
    by_cases hp : p.path.length < G.m
    · have a1 : g1 p = 0 := by by_contra h; have := h3 p h; omega
      have a2 : g2 p = 0 := by by_contra h; have := h4 p h; omega
      rw [a1, a2] at this; simpa using this
    · have a1 : t1 p = 0 := by by_contra h; exact hp (h1 p h)
      have a2 : t2 p = 0 := by by_contra h; exact hp (h2 p h)
      rw [a1, a2]
  subst ht
  exact ⟨rfl, add_left_cancel e⟩

theorem split_trunc (f : PathAlgebra k G.Q) :
    f = f.filter (fun p => p.path.length < G.m) + f.filter (fun p => ¬ p.path.length < G.m) := by
  ext p
  simp only [Finsupp.add_apply, Finsupp.filter_apply]
  split_ifs <;> simp

theorem filter_trunc (f : PathAlgebra k G.Q) :
    InTruncated G.m (f.filter (fun p => p.path.length < G.m)) := by
  intro p hp
  by_contra h
  exact hp (by simp [Finsupp.filter_apply, h])

theorem filter_Rm (f : PathAlgebra k G.Q) :
    InArrowIdealPow G.m (f.filter (fun p => ¬ p.path.length < G.m)) := by
  intro p hp
  by_contra h
  exact hp (by simp [Finsupp.filter_apply]; intro h'; omega)

theorem adm (f : PathAlgebra k G.Q) (hf : phiL G f = 0) :
    ∀ p : QuiverPath G.Q, f p ≠ 0 → 2 ≤ p.path.length := by
  classical
  set f0 : PathAlgebra k G.Q := ∑ v, Finsupp.single (nilP v) (f (nilP v)) with hf0
  set f1 : PathAlgebra k G.Q := ∑ a, Finsupp.single (arrP a) (f (arrP a)) with hf1
  set f2 : PathAlgebra k G.Q := f.filter (fun p => 2 ≤ p.path.length) with hf2
  have e0 : ∀ p, f0 p = if p.path.length = 0 then f p else 0 := by
    intro p
    rw [hf0, Finsupp.finsetSum_apply]
    split_ifs with h
    · rw [len0 p h]
      rw [Finset.sum_eq_single p.src]
      · simp
      · intro v _ hv; rw [Finsupp.single_apply, if_neg]; intro e; exact hv (nilP_inj e)
      · simp
    · apply Finset.sum_eq_zero; intro v _
      rw [Finsupp.single_apply, if_neg]; intro e; apply h; rw [← e]; rfl
  have e1 : ∀ p, f1 p = if p.path.length = 1 then f p else 0 := by
    intro p
    rw [hf1, Finsupp.finsetSum_apply]
    split_ifs with h
    · obtain ⟨a, rfl⟩ := len1 p h
      rw [Finset.sum_eq_single a]
      · simp
      · intro v _ hv; rw [Finsupp.single_apply, if_neg]; intro e; exact hv (arrP_inj e)
      · simp
    · apply Finset.sum_eq_zero; intro v _
      rw [Finsupp.single_apply, if_neg]; intro e; apply h; rw [← e]; rfl
  have hsum : f = f0 + f1 + f2 := by
    ext p
    simp only [Finsupp.add_apply, e0, e1, hf2, Finsupp.filter_apply]
    split_ifs <;> first | (exfalso; omega) | simp
  have p0 : phiL G f0 = ∑ v, f (nilP v) • G.e v := by
    rw [hf0, map_sum]; simp [phi_single, evalPath_nilP]
  have p1 : phiL G f1 = ∑ a, f (arrP a) • G.x a := by
    rw [hf1, map_sum]; simp [phi_single, evalPath_arrP]
  have p2 : InIdealPow (k := k) G.J 2 (phiL G f2) := by
    rw [phi_sum, ← mem_Jp]
    apply Submodule.sum_mem; intro p hp
    apply Submodule.smul_mem
    have : 2 ≤ p.path.length := by
      rw [Finsupp.mem_support_iff, hf2, Finsupp.filter_apply] at hp
      by_contra h; exact hp (if_neg h)
    exact pow_mono G this (eval_pow G p.path)
  have hJ1 : G.J (phiL G f1) := by
    rw [p1]
    have : ∀ s : Finset (Fin G.Q.numArrows), G.J (∑ a ∈ s, f (arrP a) • G.x a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using G.j_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact G.j_add _ _ (G.j_smul _ _ (G.x_mem_J a)) ih
    exact this _
  have hJ2 : G.J (phiL G f2) := J_of_pow G p2 (by omega)
  rw [hsum, map_add, map_add] at hf
  have c0 : ∀ v, f (nilP v) = 0 := by
    have := G.basic_indep (fun v => f (nilP v))
    rw [listsum_eq, ← p0] at this
    apply this
    have : phiL G f0 = (-1 : k) • (phiL G f1 + phiL G f2) := by
      rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hf)
    rw [this]
    exact G.j_smul _ _ (G.j_add _ _ hJ1 hJ2)
  have hf0z : phiL G f0 = 0 := by rw [p0]; simp [c0]
  have c1 : ∀ a, f (arrP a) = 0 := by
    have := G.x_indep (fun a => f (arrP a))
    rw [listsum_eq, ← p1] at this
    apply this
    have : phiL G f1 = (-1 : k) • phiL G f2 := by
      rw [neg_one_smul]; rw [hf0z, zero_add] at hf; exact eq_neg_of_add_eq_zero_left hf
    rw [this]; exact InIdealPow.smul _ p2
  intro p hp
  by_contra h
  rcases (show p.path.length = 0 ∨ p.path.length = 1 by omega) with h' | h'
  · rw [len0 p h'] at hp; exact hp (c0 _)
  · obtain ⟨a, rfl⟩ := len1 p h'; exact hp (c1 a)

end dd

section lin
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat} (G : BasicGabrielDatum k A D)

theorem repr_sum (a : A) : ∑ i, G.coord a i • G.basis i = a := by
  rw [← listsum_eq]; exact (G.coord_repr a).symm

theorem coord_of_sum (c : Fin D → k) : G.coord (∑ i, c i • G.basis i) = c := by
  funext r
  have := G.coord_unique (fun i => G.coord (∑ i, c i • G.basis i) i - c i)
  rw [listsum_eq] at this
  have h := this (by
    simp only [sub_smul, Finset.sum_sub_distrib, repr_sum, sub_self]) r
  exact sub_eq_zero.1 h

noncomputable def cE : A ≃ₗ[k] (Fin D → k) where
  toFun := G.coord
  invFun c := ∑ i, c i • G.basis i
  left_inv a := repr_sum G a
  right_inv c := coord_of_sum G c
  map_add' a b := by
    have : a + b = ∑ i, (G.coord a i + G.coord b i) • G.basis i := by
      simp only [add_smul, Finset.sum_add_distrib, repr_sum]
    rw [this, coord_of_sum]; rfl
  map_smul' c a := by
    have : c • a = ∑ i, (c * G.coord a i) • G.basis i := by
      simp only [mul_smul, ← Finset.smul_sum, repr_sum]
    rw [this, coord_of_sum]; rfl

theorem cE_apply (a : A) : cE G a = G.coord a := rfl

theorem finrank_A (G : BasicGabrielDatum k A D) : Module.finrank k A = D := by
  rw [LinearEquiv.finrank_eq (cE G)]; simp

theorem findim_A (G : BasicGabrielDatum k A D) : FiniteDimensional k A := LinearEquiv.finiteDimensional (cE G).symm

noncomputable def cL : (Fin (pathsLt G.Q G.m).length → k) →ₗ[k] PathAlgebra k G.Q :=
  ∑ j, (Finsupp.lsingle ((pathsLt G.Q G.m).get j)).comp (LinearMap.proj j)

theorem cL_apply (c : Fin (pathsLt G.Q G.m).length → k) :
    cL G c = ∑ j, Finsupp.single ((pathsLt G.Q G.m).get j) (c j) := by
  simp [cL]

theorem combPaths_eq (c : Fin (pathsLt G.Q G.m).length → k) :
    combPaths G.Q G.m c = cL G c := by
  rw [cL_apply, combPaths, listsum_eq]

theorem get_inj : Function.Injective (pathsLt G.Q G.m).get :=
  List.nodup_iff_injective_get.1 (nodup_pathsLt _)

theorem cL_at (c : Fin (pathsLt G.Q G.m).length → k) (j : Fin (pathsLt G.Q G.m).length) :
    cL G c ((pathsLt G.Q G.m).get j) = c j := by
  classical
  rw [cL_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [Finsupp.single_apply, if_neg]
    intro e; exact hi (get_inj G e)
  · simp

theorem cL_inj : Function.Injective (cL G) := by
  intro c1 c2 h
  funext j
  rw [← cL_at G c1 j, ← cL_at G c2 j, h]

theorem cL_trunc (c : Fin (pathsLt G.Q G.m).length → k) : InTruncated G.m (cL G c) := by
  classical
  intro p hp
  rw [cL_apply, Finsupp.finsetSum_apply] at hp
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [Finsupp.single_apply] at hj
  split_ifs at hj with e
  · rw [← mem_pathsLt, ← e]; exact List.get_mem _ _
  · exact absurd rfl hj

theorem trunc_eq (f : PathAlgebra k G.Q) (hf : InTruncated G.m f) :
    cL G (fun j => f ((pathsLt G.Q G.m).get j)) = f := by
  ext p
  by_cases hp : p.path.length < G.m
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ((mem_pathsLt G.m p).2 hp)
    rw [cL_at]
  · have a1 : f p = 0 := by by_contra h; exact hp (hf p h)
    rw [a1]
    by_contra h; exact hp (cL_trunc G _ p h)

theorem phi_cL (c : Fin (pathsLt G.Q G.m).length → k) :
    phiL G (cL G c) = ∑ j, c j • evalPath G.e G.x ((pathsLt G.Q G.m).get j) := by
  rw [cL_apply, map_sum]; simp [phi_single]

theorem kernel_iff (c : Fin (pathsLt G.Q G.m).length → k) :
    InMatrixKernel G c ↔ phiL G (cL G c) = 0 := by
  have h : ∀ r, ((List.finRange (pathsLt G.Q G.m).length).map
      fun j => evalMatrix G r j * c j).sum = cE G (phiL G (cL G c)) r := by
    intro r
    rw [listsum_eq, phi_cL, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro j _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  unfold InMatrixKernel
  simp only [h]
  constructor
  · intro hr
    have : cE G (phiL G (cL G c)) = 0 := funext hr
    simpa using this
  · intro h0 r; rw [h0]; simp

noncomputable def Kt : Submodule k (PathAlgebra k G.Q) := Trunc G G.m ⊓ LinearMap.ker (phiL G)

theorem mem_Kt (f : PathAlgebra k G.Q) : f ∈ Kt G ↔ InTruncated G.m f ∧ phiL G f = 0 :=
  Iff.rfl

theorem Kt_eq : Kt G = (LinearMap.ker ((phiL G).comp (cL G))).map (cL G) := by
  ext f
  rw [mem_Kt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨_, ?_, trunc_eq G f h1⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, trunc_eq G f h1, h2]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨cL_trunc G c, hc⟩

theorem finrank_Kt : Module.finrank k (Kt G) + D = (pathsLt G.Q G.m).length := by
  have hr := LinearMap.finrank_range_add_finrank_ker ((phiL G).comp (cL G))
  have htop : LinearMap.range ((phiL G).comp (cL G)) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨f, hf, rfl⟩ := phi_surj G a
    exact ⟨_, by rw [LinearMap.comp_apply, trunc_eq G f hf]⟩
  rw [htop, finrank_top, finrank_A G, Module.finrank_fin_fun] at hr
  have : Module.finrank k (Kt G) =
      Module.finrank k (LinearMap.ker ((phiL G).comp (cL G))) := by
    rw [Kt_eq]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective (cL G) (cL_inj G) _)).symm
  omega

instance findim_Kt : FiniteDimensional k (Kt G) := by
  rw [Kt_eq]
  exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective (cL G) (cL_inj G) _)

end lin

section blk
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat} (G : BasicGabrielDatum k A D)

noncomputable def Pb (u w : Fin G.Q.numVerts) : PathAlgebra k G.Q →ₗ[k] PathAlgebra k G.Q where
  toFun f := f.filter (fun p => p.src = u ∧ p.tgt = w)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem Pb_apply (u w : Fin G.Q.numVerts) (f : PathAlgebra k G.Q) (p : QuiverPath G.Q) :
    Pb G u w f p = if p.src = u ∧ p.tgt = w then f p else 0 := Finsupp.filter_apply _ _ _

theorem pierce_Pb (u w : Fin G.Q.numVerts) (f : PathAlgebra k G.Q) :
    pierceBlock u w f = Pb G u w f := pierce_eq u w f

theorem phi_pierce (u w : Fin G.Q.numVerts) (f : PathAlgebra k G.Q) :
    phiL G (pierceBlock u w f) = G.e w * phiL G f * G.e u := by
  unfold pierceBlock
  rw [phi_mul, phi_mul, phi_single, phi_single, one_smul, one_smul,
    show (⟨w, w, .nil w⟩ : QuiverPath G.Q) = nilP w from rfl,
    show (⟨u, u, .nil u⟩ : QuiverPath G.Q) = nilP u from rfl, evalPath_nilP, evalPath_nilP,
    mul_assoc]

theorem Pb_Kt (u w : Fin G.Q.numVerts) {f : PathAlgebra k G.Q} (hf : f ∈ Kt G) :
    Pb G u w f ∈ Kt G := by
  rw [mem_Kt] at hf ⊢
  refine ⟨fun p hp => hf.1 p ?_, ?_⟩
  · rw [Pb_apply] at hp
    split_ifs at hp
    · exact hp
    · exact absurd rfl hp
  · rw [← pierce_Pb, phi_pierce, hf.2]; simp

theorem sum_Pb (f : PathAlgebra k G.Q) : ∑ u, ∑ w, Pb G u w f = f := by
  ext p
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.finsetSum_apply, Pb_apply, ite_and]
  rw [Finset.sum_eq_single p.src]
  · simp
  · intro u _ hu; simp [Ne.symm hu]
  · simp

theorem Pb_idem (u w : Fin G.Q.numVerts) (f : PathAlgebra k G.Q) :
    Pb G u w (Pb G u w f) = Pb G u w f := by
  ext p; simp only [Pb_apply]; split_ifs <;> rfl

theorem Pb_ne (u w u' w' : Fin G.Q.numVerts) (h : ¬ (u = u' ∧ w = w')) (f : PathAlgebra k G.Q) :
    Pb G u w (Pb G u' w' f) = 0 := by
  ext p; simp only [Pb_apply, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with h1 h2 <;> try rfl
  exact absurd ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩ h

def Kb (b : Fin G.Q.numVerts × Fin G.Q.numVerts) : Submodule k (PathAlgebra k G.Q) where
  carrier := {f | f ∈ Kt G ∧ Pb G b.1 b.2 f = f}
  zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
  add_mem' := fun h1 h2 => ⟨Submodule.add_mem _ h1.1 h2.1, by rw [map_add, h1.2, h2.2]⟩
  smul_mem' := fun c _ h => ⟨Submodule.smul_mem _ c h.1, by rw [map_smul, h.2]⟩

theorem Kb_le (b : Fin G.Q.numVerts × Fin G.Q.numVerts) : Kb G b ≤ Kt G := fun _ h => h.1

instance findim_Kb (b : Fin G.Q.numVerts × Fin G.Q.numVerts) : FiniteDimensional k (Kb G b) :=
  Submodule.finiteDimensional_of_le (Kb_le G b)

instance free_Kb (b : Fin G.Q.numVerts × Fin G.Q.numVerts) : Module.Free k (Kb G b) :=
  @Module.Free.of_divisionRing k (Kb G b) _ (Kb G b).addCommGroup (Kb G b).module

abbrev Idx := Σ b : Fin G.Q.numVerts × Fin G.Q.numVerts, Fin (Module.finrank k (Kb G b))

noncomputable def Vf (i : Idx G) : PathAlgebra k G.Q :=
  ((Module.finBasis k (Kb G i.1)) i.2 : PathAlgebra k G.Q)

theorem Vf_mem (i : Idx G) : Vf G i ∈ Kb G i.1 := ((Module.finBasis k (Kb G i.1)) i.2).2

theorem Vf_li : LinearIndependent k (Vf G) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨b0, i0⟩ := i
  have h := congrArg (Pb G b0.1 b0.2) hg
  rw [map_sum, map_zero, Fintype.sum_sigma] at h
  rw [Finset.sum_eq_single b0] at h
  · simp only [map_smul] at h
    have h' : ∀ j, Pb G b0.1 b0.2 (Vf G ⟨b0, j⟩) = Vf G ⟨b0, j⟩ := fun j => (Vf_mem G ⟨b0, j⟩).2
    simp only [h'] at h
    have h2 : (∑ j, g ⟨b0, j⟩ • (Module.finBasis k (Kb G b0)) j) = 0 := by
      apply Subtype.ext
      simpa [Vf] using h
    have := congrArg (fun x => (Module.finBasis k (Kb G b0)).repr x i0) h2
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    simp only [Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this
  · intro b _ hb
    apply Finset.sum_eq_zero; intro j _
    rw [map_smul]
    have := (Vf_mem G ⟨b, j⟩).2
    rw [← this, Pb_ne, smul_zero]
    intro e; exact hb (Prod.ext e.1.symm e.2.symm)
  · simp

theorem span_Vf : Submodule.span k (Set.range (Vf G)) = Kt G := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Kb_le G _ (Vf_mem G i)
  · intro f hf
    rw [← sum_Pb G f]
    apply Submodule.sum_mem; intro u _
    apply Submodule.sum_mem; intro w _
    have hx : Pb G u w f ∈ Kb G (u, w) := ⟨Pb_Kt G u w hf, Pb_idem G u w f⟩
    have e := (Module.finBasis k (Kb G (u, w))).sum_repr ⟨_, hx⟩
    have e' := congrArg Subtype.val e
    simp only [Submodule.coe_sum, Submodule.coe_smul] at e'
    rw [← e']
    apply Submodule.sum_mem; intro j _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨(u, w), j⟩, rfl⟩

theorem finrank_Kt_card : Module.finrank k (Kt G) = Fintype.card (Idx G) := by
  rw [← span_Vf G]; exact finrank_span_eq_card (Vf_li G)

end blk

section fin
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat} (G : BasicGabrielDatum k A D)

noncomputable def B0 (t : Fin (Fintype.card (Idx G))) : PathAlgebra k G.Q :=
  Vf G ((Fintype.equivFin (Idx G)).symm t)

theorem B0_li : LinearIndependent k (B0 G) :=
  (Vf_li G).comp _ (Fintype.equivFin (Idx G)).symm.injective

theorem B0_span : Submodule.span k (Set.range (B0 G)) = Kt G := by
  rw [← span_Vf G]
  congr 1
  exact (Fintype.equivFin (Idx G)).symm.surjective.range_comp _

theorem B0_mem (t : Fin (Fintype.card (Idx G))) : B0 G t ∈ Kt G := by
  rw [← B0_span G]; exact Submodule.subset_span ⟨t, rfl⟩

theorem B0_unique (c c' : Fin (Fintype.card (Idx G)) → k)
    (h : ∑ t, c t • B0 G t = ∑ t, c' t • B0 G t) : c = c' := by
  funext t
  have := Fintype.linearIndependent_iff.1 (B0_li G) (c - c') (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]) t
  simpa [sub_eq_zero] using this

theorem combo_mem (c : Fin (Fintype.card (Idx G)) → k) : ∑ t, c t • B0 G t ∈ Kt G :=
  Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (B0_mem G t)

theorem exists_combo (f : PathAlgebra k G.Q) (hf : f ∈ Kt G) :
    ∃ c : Fin (Fintype.card (Idx G)) → k, ∑ t, c t • B0 G t = f := by
  rw [← B0_span G] at hf
  exact (Submodule.mem_span_range_iff_exists_fun k).1 hf

theorem phi_f1 (f : PathAlgebra k G.Q) (hf : phiL G f = 0) :
    phiL G (f.filter (fun p => p.path.length < G.m)) = 0 := by
  have := congrArg (phiL G) (split_trunc G f)
  rw [map_add, phi_Rm G _ (filter_Rm G f), add_zero] at this
  rw [← this, hf]

theorem ideal_fwd_Rm (S : PathAlgebra k G.Q → Prop)
    (hS : ∀ p : QuiverPath G.Q, p ∈ pathsOfLength G.Q G.m → S (Finsupp.single p 1))
    (g : PathAlgebra k G.Q) (hg : InArrowIdealPow G.m g) : InTwoSidedIdealGen S g := by
  rw [← Finsupp.sum_single g]
  apply Finset.sum_induction _ (InTwoSidedIdealGen S) (fun _ _ => InTwoSidedIdealGen.add)
    InTwoSidedIdealGen.zero
  intro p hp
  have hl := hg p (Finsupp.mem_support_iff.1 hp)
  obtain ⟨s, t, r⟩ := p
  obtain ⟨v, p1, q, hq, rfl⟩ := split_path r G.m hl
  have e := pathMul_single p1 q (g ⟨s, t, p1.comp q⟩) (1 : k)
  rw [mul_one] at e
  rw [← e]
  exact InTwoSidedIdealGen.mul_left _
    (InTwoSidedIdealGen.mem (hS _ ((mem_pathsOfLength _ _).2 hq)))

end fin

end OMA.S_mo_139418.Pf

open OMA.S_mo_139418 OMA.S_mo_139418.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_139418.main := by
  intro k A _ _ _ D G phi I
  simp only [phi, I, phi_eq]
  refine ⟨⟨map_zero _, map_add _, map_smul _, phi_one G, phi_mul G,
      fun a => (phi_surj G a).imp fun f h => h.2,
      ⟨⟨G.m, G.m_ge_two, fun f hf => phi_Rm G f hf⟩, fun f hf => adm G f hf⟩⟩,
    ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro f hf
    refine ⟨(f.filter (fun p => p.path.length < G.m), f.filter (fun p => ¬ p.path.length < G.m)),
      ⟨phi_f1 G f hf, filter_trunc G f, filter_Rm G f, split_trunc G f⟩, ?_⟩
    rintro ⟨g1, g2⟩ ⟨_, h1, h2, e⟩
    have := decomp_unique G g1 _ g2 _ h1 (filter_trunc G f) h2 (filter_Rm G f)
      (e.symm.trans (split_trunc G f))
    exact Prod.ext this.1 this.2
  · intro f1 f2 h1 _ h2
    rw [map_add, h1, phi_Rm G f2 h2, add_zero]
  · intro f hf
    refine ⟨⟨fun h u w => ?_, fun h => ?_⟩, fun h p hp => ⟨adm G f h p hp, hf p hp⟩⟩
    · rw [phi_pierce, h]; simp
    · rw [← sum_Pb G f, map_sum]
      apply Finset.sum_eq_zero; intro u _
      rw [map_sum]
      apply Finset.sum_eq_zero; intro w _
      rw [← pierce_Pb]; exact h u w
  · intro c
    rw [kernel_iff, combPaths_eq]
    exact ⟨fun h => ⟨h, cL_trunc G c⟩, fun h => h.1⟩
  · intro c1 c2 h
    rw [combPaths_eq, combPaths_eq] at h
    exact cL_inj G h
  · intro f hf htr
    refine ⟨fun j => f ((pathsLt G.Q G.m).get j), ?_, ?_⟩
    · rw [kernel_iff, trunc_eq G f htr]; exact hf
    · rw [combPaths_eq, trunc_eq G f htr]
  · refine ⟨Fintype.card (Idx G), B0 G, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← finrank_Kt_card]; exact finrank_Kt G
    · intro t
      have hm := Vf_mem G ((Fintype.equivFin (Idx G)).symm t)
      refine ⟨hm.1.2, hm.1.1, ((Fintype.equivFin (Idx G)).symm t).1.1,
        ((Fintype.equivFin (Idx G)).symm t).1.2, ?_⟩
      rw [pierce_Pb]; exact hm.2
    · intro f hf htr
      obtain ⟨c, hc⟩ := exists_combo G f ⟨htr, hf⟩
      refine ⟨c, by beta_reduce; rw [listsum_eq]; exact hc.symm, ?_⟩
      intro c' hc'
      rw [listsum_eq] at hc'
      exact B0_unique G c' c (hc'.symm.trans hc.symm)
    · intro f hf
      obtain ⟨c, hc⟩ := exists_combo G _ ⟨filter_trunc G f, phi_f1 G f hf⟩
      refine ⟨(c, f.filter (fun p => ¬ p.path.length < G.m)), ⟨filter_Rm G f, ?_⟩, ?_⟩
      · rw [listsum_eq, hc]; exact split_trunc G f
      · rintro ⟨c', g'⟩ ⟨hg', e'⟩
        rw [listsum_eq] at e'
        have := decomp_unique G _ _ g' _ (combo_mem G c').1 (filter_trunc G f) hg'
          (filter_Rm G f) (e'.symm.trans (split_trunc G f))
        have hcc := B0_unique G c' c (this.1.trans hc.symm)
        exact Prod.ext hcc this.2
    · intro f
      constructor
      · intro hf
        obtain ⟨c, hc⟩ := exists_combo G _ ⟨filter_trunc G f, phi_f1 G f hf⟩
        rw [split_trunc G f, ← hc]
        apply InTwoSidedIdealGen.add
        · apply Finset.sum_induction _ _ (fun _ _ => InTwoSidedIdealGen.add)
            InTwoSidedIdealGen.zero
          intro t _
          exact InTwoSidedIdealGen.smul _ (InTwoSidedIdealGen.mem (Or.inl ⟨t, rfl⟩))
        · exact ideal_fwd_Rm G _ (fun p hp => Or.inr ⟨p, hp, rfl⟩) _ (filter_Rm G f)
      · intro h
        induction h with
        | mem hS =>
          rcases hS with ⟨t, rfl⟩ | ⟨p, hp, rfl⟩
          · exact (B0_mem G t).2
          · rw [phi_single, one_smul]
            exact eval_zero_of_ge G p (le_of_eq ((mem_pathsOfLength _ _).1 hp).symm)
        | zero => exact map_zero _
        | add _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
        | smul c _ ih => rw [map_smul, ih, smul_zero]
        | mul_left g _ ih => rw [phi_mul, ih, mul_zero]
        | mul_right g _ ih => rw [phi_mul, ih, zero_mul]
