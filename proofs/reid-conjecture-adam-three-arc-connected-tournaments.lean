import OMAStatements.S_reid_conjecture_adam_three_arc_connected_tournaments

/- Foundation -/
namespace ReidProof

open OMA.S_reid_conjecture_adam_three_arc_connected_tournaments

abbrev Vertex (n : ℕ) := Fin n
abbrev RelationOn (n : ℕ) := Vertex n → Vertex n → Prop

def IsTournament {n : ℕ} (D : RelationOn n) : Prop :=
  (∀ x, ¬ D x x) ∧ (∀ x y, x ≠ y → (D x y ↔ ¬ D y x))

noncomputable def cut {n : ℕ} (D : RelationOn n) (L : Finset (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun (x, y) => x ∈ L ∧ y ∉ L ∧ D x y)

@[simp] theorem mem_cut {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)} {x y : Fin n} :
    (x, y) ∈ cut D L ↔ x ∈ L ∧ y ∉ L ∧ D x y := by
  classical
  simp [cut]

theorem reach_stays {V : Type} {D : V → V → Prop} {L : Set V}
    (hclosed : ∀ x y, x ∈ L → D x y → y ∈ L) {a b : V}
    (ha : a ∈ L) (h : Relation.ReflTransGen D a b) : b ∈ L := by
  induction h with
  | refl => exact ha
  | tail _ hab ih => exact hclosed _ _ ih hab

theorem cut_lower {n k : ℕ} {D : RelationOn n} (hD : IsArcConnected D k)
    {L : Finset (Fin n)} {x y : Fin n} (hx : x ∈ L) (hy : y ∉ L) : k ≤ (cut D L).card := by
  by_contra! hcard
  have sub : ∀ p ∈ cut D L, D p.1 p.2 := by
    rintro ⟨a, b⟩ h
    exact (mem_cut.mp h).2.2
  have hclosed : ∀ a b, a ∈ (L : Set (Fin n)) →
      reverseArcs D (cut D L) a b → b ∈ (L : Set (Fin n)) := by
    intro a b ha h
    by_contra hb
    rcases h with h | h
    · exact h.2 (mem_cut.mpr ⟨ha, hb, h.1⟩)
    · exact hb (mem_cut.mp h.2).1
  exact hy (reach_stays hclosed hx (hD.2 _ sub hcard x y))

theorem exists_three_cut {n : ℕ} {D : RelationOn n} (h3 : IsArcConnected D 3)
    (h4 : ¬ IsArcConnected D 4) :
    ∃ L : Finset (Fin n), L.Nonempty ∧ (∃ y, y ∉ L) ∧ (cut D L).card = 3 := by
  classical
  have fail : ∃ F : Finset (Fin n × Fin n), (∀ p ∈ F, D p.1 p.2) ∧
      F.card < 4 ∧ ¬ IsStronglyConnected (reverseArcs D F) := by
    by_contra! hn
    exact h4 ⟨h3.1, hn⟩
  obtain ⟨F, _, hsmall, hbad⟩ := fail
  unfold IsStronglyConnected at hbad
  push Not at hbad
  obtain ⟨x, y, hxy⟩ := hbad
  let L : Finset (Fin n) := Finset.univ.filter (Relation.ReflTransGen (reverseArcs D F) x)
  have hx : x ∈ L := by simpa [L] using (Relation.ReflTransGen.refl :
    Relation.ReflTransGen (reverseArcs D F) x x)
  have hy : y ∉ L := by simpa [L] using hxy
  have sub : cut D L ⊆ F := by
    rintro ⟨a, b⟩ hm
    obtain ⟨ha, hb, hab⟩ := mem_cut.mp hm
    by_contra hnot
    have rea : Relation.ReflTransGen (reverseArcs D F) x a := by simpa [L] using ha
    have reb : Relation.ReflTransGen (reverseArcs D F) x b := rea.tail (Or.inl ⟨hab, hnot⟩)
    exact hb (by simpa [L] using reb)
  exact ⟨L, ⟨x, hx⟩, ⟨y, hy⟩,
    le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_lt (Finset.card_le_card sub) hsmall))
      (cut_lower h3 hx hy)⟩

def IsPath {V : Type} (D : V → V → Prop) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain D

noncomputable def simpleLists (V : Type) [Fintype V] : Finset (List V) := by
  classical
  exact (Finset.univ : Finset V).powerset.biUnion (fun s => s.toList.permutations.toFinset)

@[simp] theorem mem_simpleLists {V : Type} [Fintype V] {p : List V} :
    p ∈ simpleLists V ↔ p.Nodup := by
  classical
  simp only [simpleLists, Finset.mem_biUnion, Finset.mem_powerset, Finset.subset_univ, true_and,
    List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨s, hp⟩
    exact hp.nodup_iff.mpr s.nodup_toList
  · intro hp
    use p.toFinset
    exact (List.perm_ext_iff_of_nodup hp p.toFinset.nodup_toList).2 (by
      intro x
      simp)

noncomputable def pathsIn {V : Type} [Fintype V] (D : V → V → Prop) (S : Finset V)
    (x y : V) : Finset (List V) := by
  classical
  exact (simpleLists V).filter (fun p => p.IsChain D ∧ p.head? = some x ∧
    p.getLast? = some y ∧ ∀ w ∈ p, w ∈ S)

@[simp] theorem mem_pathsIn {V : Type} [Fintype V] {D : V → V → Prop} {S : Finset V}
    {x y : V} {p : List V} :
    p ∈ pathsIn D S x y ↔ IsPath D p ∧ p.head? = some x ∧
      p.getLast? = some y ∧ ∀ w ∈ p, w ∈ S := by
  classical
  simp [pathsIn, IsPath, and_assoc]

end ReidProof

/- Balances -/
namespace ReidProof

def successor (v : Fin 3) : Fin 3 := v + 1
def predecessor (v : Fin 3) : Fin 3 := v - 1

theorem successor_predecessor (v : Fin 3) : successor (predecessor v) = v := by
  fin_cases v <;> decide

private theorem predecessor_predecessor (v : Fin 3) : predecessor (predecessor v) = successor v := by
  fin_cases v <;> decide

/-- Lower bound for the combined one-crossing balance of the two outer arcs of a
three-edge bipartite path. -/
def exceptionalGap (x y : ℕ) : ℤ :=
  (x : ℤ) * y - 1 - 2 * (↑(x / 2) : ℤ) * (↑(y / 2) : ℤ) - ↑(x / 2) - ↑(y / 2)

private theorem exceptionalGap_comm (x y : ℕ) : exceptionalGap x y = exceptionalGap y x := by
  unfold exceptionalGap
  ring

private theorem exceptionalGap_parts (x y : ℕ) :
    exceptionalGap x y =
      ((↑(x / 2) : ℤ) - 1) * (2 * (↑(y / 2) : ℤ) - 1) + (↑(y / 2) : ℤ) - 2 +
        2 * (↑(x / 2) : ℤ) * (↑(y % 2) : ℤ) + 2 * (↑(y / 2) : ℤ) * (↑(x % 2) : ℤ) +
        (↑(x % 2) : ℤ) * (↑(y % 2) : ℤ) := by
  have hx : (x : ℤ) = 2 * (↑(x / 2) : ℤ) + (↑(x % 2) : ℤ) := by
    exact_mod_cast (show x = 2 * (x / 2) + x % 2 by omega)
  have hy : (y : ℤ) = 2 * (↑(y / 2) : ℤ) + (↑(y % 2) : ℤ) := by
    exact_mod_cast (show y = 2 * (y / 2) + y % 2 by omega)
  unfold exceptionalGap
  rw [hx, hy]
  ring

private theorem exceptionalGap_of_large_right (x y : ℕ) (hx : 2 ≤ x) (hy : 4 ≤ y) :
    0 ≤ exceptionalGap x y ∧ (exceptionalGap x y = 0 → x = 2 ∧ y = 4) := by
  rw [exceptionalGap_parts]
  let u : ℤ := ↑(x / 2)
  let v : ℤ := ↑(y / 2)
  let r : ℤ := ↑(x % 2)
  let s : ℤ := ↑(y % 2)
  change 0 ≤ (u - 1) * (2 * v - 1) + v - 2 + 2 * u * s + 2 * v * r + r * s ∧
    ((u - 1) * (2 * v - 1) + v - 2 + 2 * u * s + 2 * v * r + r * s = 0 → x = 2 ∧ y = 4)
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hv : 2 ≤ v := by dsimp [v]; omega
  have hr : 0 ≤ r := by positivity
  have hs : 0 ≤ s := by positivity
  have h1 : 0 ≤ (u - 1) * (2 * v - 1) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ 2 * u * s := mul_nonneg (by omega) hs
  have h3 : 0 ≤ 2 * v * r := mul_nonneg (by omega) hr
  have h4 : 0 ≤ r * s := mul_nonneg hr hs
  constructor
  · linarith only [h1, h2, h3, h4, hv]
  · intro hzero
    have hv' : v = 2 := by linarith only [h1, h2, h3, h4, hv, hzero]
    have hu' : u = 1 := by
      have he : (u - 1) * (2 * v - 1) = 0 := by linarith only [h1, h2, h3, h4, hv, hzero]
      rw [hv'] at he
      rcases mul_eq_zero.mp he with h | h
      · omega
      · norm_num at h
    have hr' : r = 0 := by
      have he : 2 * v * r = 0 := by linarith only [h1, h2, h3, h4, hv, hzero]
      rw [hv'] at he
      rcases mul_eq_zero.mp he with h | h
      · norm_num at h
      · exact h
    have hs' : s = 0 := by
      have he : 2 * u * s = 0 := by linarith only [h1, h2, h3, h4, hv, hzero]
      rw [hu'] at he
      rcases mul_eq_zero.mp he with h | h
      · norm_num at h
      · exact h
    dsimp [u, v, r, s] at hu' hv' hr' hs'
    omega

theorem exceptionalGap_ge_zero (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hlarge : 3 ≤ x ∨ 3 ≤ y) : 0 ≤ exceptionalGap x y ∧
    (exceptionalGap x y = 0 → (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2)) := by
  by_cases hyl : 4 ≤ y
  · obtain ⟨h, he⟩ := exceptionalGap_of_large_right x y hx hyl
    exact ⟨h, fun hz => Or.inl (he hz)⟩
  by_cases hxl : 4 ≤ x
  · obtain ⟨h, he⟩ := exceptionalGap_of_large_right y x hy hxl
    rw [exceptionalGap_comm]
    exact ⟨h, fun hz => Or.inr (he hz).symm⟩
  have hcases : (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 3 ∧ y = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

def outerBalance (x y a b : ℕ) : ℤ := (x : ℤ) * y - 1 - 2 * (a : ℤ) * b - a - b

private theorem exceptionalGap_le_outerBalance (x y a b : ℕ) (ha : a ≤ x / 2) (hb : b ≤ y / 2) :
    exceptionalGap x y ≤ outerBalance x y a b := by
  have ha' : (a : ℤ) ≤ ↑(x / 2) := by exact_mod_cast ha
  have hb' : (b : ℤ) ≤ ↑(y / 2) := by exact_mod_cast hb
  have hab : (a : ℤ) * b ≤ (↑(x / 2) : ℤ) * (↑(y / 2) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul ha hb
  unfold exceptionalGap outerBalance
  linarith only [ha', hb', hab]

theorem exceptional_outer_positive (x y x' y' a b c d : ℕ)
    (hx : 2 ≤ x) (hy : 3 ≤ y) (hx' : 3 ≤ x') (hy' : 2 ≤ y')
    (ha : a ≤ x / 2) (hb : b ≤ y / 2) (hc : c ≤ x' / 2) (hd : d ≤ y' / 2)
    (hzero : x = 2 → a = 0) : 0 < outerBalance x y a b + outerBalance x' y' c d := by
  have h₁ := exceptionalGap_ge_zero x y hx (by omega) (Or.inr hy)
  have h₂ := exceptionalGap_ge_zero x' y' (by omega) hy' (Or.inl hx')
  have hA := exceptionalGap_le_outerBalance x y a b ha hb
  have hB := exceptionalGap_le_outerBalance x' y' c d hc hd
  by_contra! h
  have h₁z : exceptionalGap x y = 0 := by omega
  have h₂z : exceptionalGap x' y' = 0 := by omega
  obtain ⟨hx₂, hy₄⟩ : x = 2 ∧ y = 4 := (h₁.2 h₁z).resolve_right (by omega)
  obtain ⟨hx₄, hy₂⟩ : x' = 4 ∧ y' = 2 := (h₂.2 h₂z).resolve_left (by omega)
  have ha₀ := hzero hx₂
  subst x y x' y' a
  have hbd : b ≤ 2 := by omega
  have hpos : 0 < outerBalance 2 4 0 b := by simp [outerBalance]; omega
  omega

private theorem offDiagonal_left (x y a b c d : ℕ) (hy : 2 ≤ y)
    (hc : 2 * c ≤ y) (hd : 2 * d ≤ y) (hsum : a + b + 1 ≤ x) :
    2 * (a * c + b * d) + 2 ≤ x * y := by
  have hac := Nat.mul_le_mul_left a hc
  have hbd := Nat.mul_le_mul_left b hd
  have hxy := Nat.mul_le_mul_right y hsum
  simp only [Nat.add_mul, Nat.one_mul] at hxy
  calc
    2 * (a * c + b * d) + 2 = a * (2 * c) + b * (2 * d) + 2 := by ring
    _ ≤ x * y := by omega

theorem offDiagonal_balance (x y a b c d : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (ha : 2 * a ≤ x) (hb : 2 * b ≤ x) (hc : 2 * c ≤ y) (hd : 2 * d ≤ y)
    (hsum : a + b + 1 ≤ x ∨ c + d + 1 ≤ y) : 2 * (a * c + b * d) + 2 ≤ x * y := by
  rcases hsum with h | h
  · exact offDiagonal_left x y a b c d hy hc hd h
  · simpa only [Nat.mul_comm x y, Nat.mul_comm c a, Nat.mul_comm d b] using
      offDiagonal_left y x c d a b hx ha hb h

theorem improving_index_of_sum (old new : Fin 3 → ℕ)
    (hs : ∑ i, new i < ∑ i, old i) : ∃ i, new i < old i := by
  by_contra! hn
  exact (not_le_of_gt hs) (Finset.sum_le_sum (fun i _ => hn i))

/-- Balances for one directed cyclic order of the non-neighbors of the singleton. The only
negative term left by the insertion count can be transferred to its successor group. -/
theorem closed_order_balance (m : ℕ) (s K J E : Fin 3 → ℕ) (T : Fin 3 → Fin 3 → ℕ)
    (balance : Fin 3 → ℤ)
    (hsize : ∀ v, s v ≤ m)
    (hT : ∀ v w, T v w ≤ s v)
    (hfull : ∀ v, s (successor v) = m → T (successor v) v = s v)
    (hentry : ∀ v, 2 ≤ s (successor v) → s (successor v) < m →
      1 ≤ K (successor v) ∧ J v ≤ K (successor v) ∧ J v ≤ s v)
    (hcredit : ∀ v, 2 ≤ s (successor v) → s (successor v) < m →
      K (successor v) = 1 → J v = 1 → 1 ≤ T v (successor v))
    (hbase : ∀ v, 3 * (T (successor v) v : ℤ) + T (predecessor v) v - s v + E v ≤ balance v)
    (hinsert : ∀ v, 2 ≤ s (successor v) → s (successor v) < m →
      ((K (successor v) : ℤ) - 1) * s v - J v +
        2 * (T (successor v) v : ℤ) + T (predecessor v) v + E v ≤ balance v)
    (hsmallSucc : ∀ v, s (successor v) ≤ 1 → 0 ≤ balance v)
    (hsmallPred : ∀ v, s (predecessor v) ≤ 1 → E v = 0 →
      s v ≤ 3 * T (successor v) v + T (predecessor v) v) :
    0 ≤ ∑ v, balance v := by
  classical
  let sends : Fin 3 → Prop := fun v =>
    2 ≤ s (predecessor v) ∧ 2 ≤ s (successor v) ∧ s (successor v) < m ∧
      K (successor v) = 1 ∧ J v = 1 ∧ T (successor v) v = 0 ∧ E v = 0
  let debit : Fin 3 → ℤ := fun v => if sends v then 1 else 0
  have debit_nonneg (v : Fin 3) : 0 ≤ debit v := by
    simp only [debit]
    split <;> omega
  have hincoming (v : Fin 3) (hin : sends (predecessor v)) :
      2 ≤ s (successor v) ∧ 2 ≤ s v ∧ 1 ≤ T (predecessor v) v := by
    have hc := hin
    have hcred := hcredit (predecessor v) hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
    dsimp only [sends] at hin
    rw [successor_predecessor, predecessor_predecessor] at hin
    rw [successor_predecessor] at hcred
    exact ⟨hin.1, hin.2.1, hcred⟩
  have hnet (v : Fin 3) : debit (predecessor v) ≤ balance v + debit v := by
    have hd : debit (predecessor v) ≤ (T (predecessor v) v : ℤ) := by
      by_cases hin : sends (predecessor v)
      · have hcred := (hincoming v hin).2.2
        simpa [debit, hin] using hcred
      · simp [debit, hin]
    by_cases hsmall : s (successor v) ≤ 1
    · have hn : ¬ sends (predecessor v) := fun h => by have := (hincoming v h).1; omega
      have hb := hsmallSucc v hsmall
      simpa only [debit, if_neg hn] using add_nonneg hb (debit_nonneg v)
    have hs : 2 ≤ s (successor v) := by omega
    by_cases hf : s (successor v) = m
    · have hb := hbase v
      rw [hfull v hf] at hb
      have hnc := debit_nonneg v
      omega
    have hp : s (successor v) < m := lt_of_le_of_ne (hsize (successor v)) hf
    obtain ⟨hk, hj, hjv⟩ := hentry v hs hp
    have hb := hinsert v hs hp
    by_cases hlarge : 2 ≤ K (successor v)
    · have hkz : (2 : ℤ) ≤ K (successor v) := by exact_mod_cast hlarge
      have hm : (0 : ℤ) ≤ ((K (successor v) : ℤ) - 2) * s v :=
        mul_nonneg (sub_nonneg.mpr hkz) (Int.natCast_nonneg _)
      have hmul : (s v : ℤ) ≤ ((K (successor v) : ℤ) - 1) * s v := by nlinarith only [hm]
      have hnc := debit_nonneg v
      omega
    have hk1 : K (successor v) = 1 := by omega
    simp only [hk1, Nat.cast_one, sub_self, zero_mul] at hb
    by_cases hbad : J v = 1 ∧ T (successor v) v = 0 ∧ E v = 0
    · by_cases hpred : 2 ≤ s (predecessor v)
      · have hsend : sends v := ⟨hpred, hs, hp, hk1, hbad.1, hbad.2.1, hbad.2.2⟩
        have hd1 : debit v = 1 := if_pos hsend
        omega
      · have hsp : s (predecessor v) ≤ 1 := by omega
        have hsv := hsmallPred v hsp hbad.2.2
        have hlim := hT (predecessor v) v
        have hno : ¬ sends (predecessor v) := fun hin => by have := (hincoming v hin).2.1; omega
        have hzero : debit (predecessor v) = 0 := if_neg hno
        have hb' := hbase v
        have hnc := debit_nonneg v
        omega
    · have hnc := debit_nonneg v
      omega
  have h0 := hnet 0
  have h1 := hnet 1
  have h2 := hnet 2
  change debit 2 ≤ balance 0 + debit 0 at h0
  change debit 0 ≤ balance 1 + debit 1 at h1
  change debit 1 ≤ balance 2 + debit 2 at h2
  rw [Fin.sum_univ_three]
  omega

end ReidProof

/- Cycles -/
namespace ReidProof

open OMA.S_reid_conjecture_adam_three_arc_connected_tournaments

def steps {V : Type} : List V → List (V × V)
  | x :: y :: rest => (x, y) :: steps (y :: rest)
  | _ => []

private theorem zip_close {V : Type} (b x : V) (t : List V) :
    (x :: t).zip (t ++ [b]) = steps (x :: t) ++ [((x :: t).getLast (by simp), b)] := by
  induction t generalizing x with
  | nil => rfl
  | cons y t ih => simp [steps, ih y]

theorem isChain_iff_steps {V : Type} (D : V → V → Prop) (p : List V) :
    p.IsChain D ↔ ∀ e ∈ steps p, D e.1 e.2 := by
  induction p with
  | nil => simp [steps]
  | cons x t ih =>
    cases t with
    | nil => simp [steps]
    | cons y t => simp [steps, List.isChain_cons_cons, ih]

private theorem snd_mem_tail {V : Type} {x : V} {t : List V} {e : V × V}
    (h : e ∈ steps (x :: t)) : e.2 ∈ t := by
  induction t generalizing x with
  | nil => simp [steps] at h
  | cons y t ih =>
    simp only [steps, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (ih h)

def edgeList {V : Type} (p : List V) : List (V × V) := p.zip (p.rotate 1)

theorem edgeList_cons {V : Type} (x : V) (t : List V) :
    edgeList (x :: t) = steps (x :: t) ++ [((x :: t).getLast (by simp), x)] := by
  simpa [edgeList] using zip_close x x t

private theorem map_fst_edgeList {V : Type} (p : List V) :
    (edgeList p).map Prod.fst = p := by
  apply List.map_fst_zip
  simp [List.length_rotate]

theorem edgeList_length {V : Type} (p : List V) : (edgeList p).length = p.length := by
  simpa only [List.length_map] using congrArg List.length (map_fst_edgeList p)

private theorem edgeList_rotate {V : Type} (p : List V) (i : ℕ) :
    edgeList (p.rotate i) = (edgeList p).rotate i := by
  unfold edgeList
  rw [List.zip_eq_zipWith, List.zip_eq_zipWith,
    List.zipWith_rotate_distrib _ _ _ _ (by simp [List.length_rotate]),
    List.rotate_rotate, List.rotate_rotate, Nat.add_comm i 1]

theorem zip_left_unique {V W : Type} {xs : List V} {ys : List W}
    (hn : xs.Nodup) {v : V} {y z : W} (hy : (v, y) ∈ xs.zip ys)
    (hz : (v, z) ∈ xs.zip ys) : y = z := by
  induction xs generalizing ys with
  | nil => simp at hy
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons a ys =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hy hz
      obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
      rcases hy with ⟨rfl, rfl⟩ | hy <;> rcases hz with ⟨hx, rfl⟩ | hz
      · rfl
      · exact (hnot (List.of_mem_zip hz).1).elim
      · exact (hnot (hx ▸ (List.of_mem_zip hy).1)).elim
      · exact ih htail hy hz

private theorem edgeList_left_unique {V : Type} {p : List V} (hn : p.Nodup)
    {v y z : V} (hy : (v, y) ∈ edgeList p) (hz : (v, z) ∈ edgeList p) : y = z :=
  zip_left_unique hn hy hz

private theorem equal_of_steps {V : Type} (E : V → V → Prop)
    (hfun : ∀ a b c, E a b → E a c → b = c) (x : V) (p q : List V)
    (hl : p.length = q.length) (hp : (x :: p).IsChain E) (hq : (x :: q).IsChain E) :
    p = q := by
  induction p generalizing x q with
  | nil => cases q <;> simp_all
  | cons a p ih =>
    cases q with
    | nil => simp at hl
    | cons b q =>
      obtain ⟨hxa, hp⟩ := List.isChain_cons_cons.mp hp
      obtain ⟨hxb, hq⟩ := List.isChain_cons_cons.mp hq
      have hab := hfun x a b hxa hxb
      subst b
      exact congrArg (a :: ·) (ih a q (by simpa using hl) hp hq)

private theorem edgeList_nodup {V : Type} {p : List V} (hn : p.Nodup) :
    (edgeList p).Nodup := by
  apply List.Nodup.of_map (f := Prod.fst)
  simpa only [map_fst_edgeList] using hn

noncomputable def edgeSet {V : Type} (p : List V) : Finset (V × V) := by
  classical
  exact (edgeList p).toFinset

@[simp] theorem mem_edgeSet {V : Type} {p : List V} {e : V × V} :
    e ∈ edgeSet p ↔ e ∈ edgeList p := by
  classical
  simp [edgeSet]

theorem edgeSet_eq_of_rotate {V : Type} (p : List V) (i : ℕ) :
    edgeSet (p.rotate i) = edgeSet p := by
  classical
  ext e
  simp [edgeSet, edgeList_rotate, List.mem_rotate]

theorem edgeSet_inj_of_head {V : Type} {p q : List V} {b : V}
    (hp : p.Nodup) (hq : q.Nodup) (hpb : p.head? = some b) (hqb : q.head? = some b)
    (he : edgeSet p = edgeSet q) : p = q := by
  classical
  have hl : p.length = q.length := by
    simpa only [edgeSet, List.toFinset_card_of_nodup (edgeList_nodup hp),
      List.toFinset_card_of_nodup (edgeList_nodup hq), edgeList_length] using
      congrArg Finset.card he
  cases p with
  | nil => simp at hpb
  | cons x p =>
    cases q with
    | nil => simp at hqb
    | cons y q =>
      simp only [List.head?_cons, Option.some.injEq] at hpb hqb
      subst x y
      let E : V → V → Prop := fun a c => (a, c) ∈ edgeList (b :: p)
      apply congrArg (b :: ·)
      refine equal_of_steps E (fun _ _ _ => edgeList_left_unique hp) b p q (by simpa using hl) ?_ ?_
      · exact (isChain_iff_steps _ _).2 fun e hm => by
          change e ∈ edgeList (b :: p)
          rw [edgeList_cons]
          exact List.mem_append_left _ hm
      · apply (isChain_iff_steps _ _).2
        intro e hm
        have eqMem : e ∈ edgeSet (b :: q) := by
          simp [edgeSet, edgeList_cons, hm]
        rw [← he] at eqMem
        simpa [E, edgeSet] using eqMem

noncomputable def cycleFinset {n : ℕ} (D : RelationOn n) : Finset (Finset (Fin n × Fin n)) := by
  classical
  exact ((simpleLists (Fin n)).filter fun p => 3 ≤ p.length ∧
    ∀ e ∈ edgeList p, D e.1 e.2).image edgeSet

private theorem edgeSet_fin_eq {n : ℕ} (p : List (Fin n)) :
    edgeSet p = (p.zip (p.rotate 1)).toFinset := by
  ext e
  simp [edgeSet, edgeList]

theorem mem_cycleFinset {n : ℕ} {D : RelationOn n} {C : Finset (Fin n × Fin n)} :
    C ∈ cycleFinset D ↔ C ∈ cycles D := by
  classical
  simp [cycleFinset, cycles, edgeSet_fin_eq, edgeList, Vertex, eq_comm, and_assoc]

theorem cycleFinset_edge {n : ℕ} {D : RelationOn n} {C : Finset (Fin n × Fin n)}
    (hc : C ∈ cycleFinset D) {e : Fin n × Fin n} (he : e ∈ C) : D e.1 e.2 := by
  obtain ⟨p, _, _, h, rfl⟩ := mem_cycleFinset.1 hc
  exact h e (List.mem_toFinset.1 he)

theorem card_cycleFinset {n : ℕ} (D : RelationOn n) : (cycleFinset D).card = (cycles D).ncard := by
  have h : (cycleFinset D : Set (Finset (Fin n × Fin n))) = cycles D := by
    ext C
    exact mem_cycleFinset
  rw [← h, Set.ncard_coe_finset]

def addArc {n : ℕ} (D : RelationOn n) (a b : Fin n) : RelationOn n :=
  fun x y => D x y ∨ (x = a ∧ y = b)

def deleteArc {n : ℕ} (D : RelationOn n) (a b : Fin n) : RelationOn n :=
  fun x y => D x y ∧ ¬ (x = a ∧ y = b)

theorem addArc_deleteArc {n : ℕ} {D : RelationOn n} {a b : Fin n} (hab : D a b) :
    addArc (deleteArc D a b) a b = D := by
  ext x y
  simp only [addArc, deleteArc]
  constructor
  · rintro (⟨hd, _⟩ | ⟨rfl, rfl⟩)
    · exact hd
    · exact hab
  · intro hd
    by_cases he : x = a ∧ y = b
    · exact Or.inr he
    · exact Or.inl ⟨hd, he⟩

noncomputable def longPaths {n : ℕ} (D : RelationOn n) (a b : Fin n) : Finset (List (Fin n)) := by
  classical
  exact (pathsIn D Finset.univ a b).filter fun p => 3 ≤ p.length

theorem mem_longPaths {n : ℕ} {D : RelationOn n} {a b : Fin n} {p : List (Fin n)} :
    p ∈ longPaths D a b ↔ p.Nodup ∧ p.IsChain D ∧ p.head? = some a ∧
      p.getLast? = some b ∧ 3 ≤ p.length := by
  classical
  simp [longPaths, IsPath, and_assoc]

private theorem cycleFinset_addArc_split {n : ℕ} (D : RelationOn n) (a b : Fin n) :
    cycleFinset (addArc D a b) = cycleFinset D ∪ (longPaths D b a).image edgeSet := by
  classical
  ext C
  rw [Finset.mem_union, Finset.mem_image, mem_cycleFinset, mem_cycleFinset]
  constructor
  · rintro ⟨p, hn, hl, hedges, rfl⟩
    change ∀ e ∈ edgeList p, addArc D a b e.1 e.2 at hedges
    by_cases hmark : (a, b) ∈ edgeList p
    · have hb : b ∈ p := by
        simpa [edgeList, List.mem_rotate] using (List.of_mem_zip hmark).2
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hb
      have hi' : i < p.length := (List.getElem?_eq_some_iff.1 hi).choose
      generalize hq : p.rotate i = q
      have hhead : q.head? = some b := by rw [← hq, List.head?_rotate hi', hi]
      have hnodup : q.Nodup := hq ▸ List.nodup_rotate.mpr hn
      have hlen : 3 ≤ q.length := by simpa [← hq, List.length_rotate] using hl
      have hmem : ∀ e, e ∈ edgeList q ↔ e ∈ edgeList p := by intro e; simp [← hq, edgeList_rotate]
      have hc : edgeSet q = (p.zip (p.rotate 1)).toFinset := by
        rw [← hq, edgeSet_eq_of_rotate, edgeSet_fin_eq]
      have hrest : q.IsChain D ∧ q.getLast? = some a := by
        cases q with
        | nil => simp at hhead
        | cons x t =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst x
          have hnot : b ∉ t := (List.nodup_cons.mp hnodup).1
          have hs : ∀ e ∈ steps (b :: t), e.2 ≠ b := fun e he h =>
            hnot (h ▸ snd_mem_tail he)
          constructor
          · apply (isChain_iff_steps _ _).2
            intro e he
            have he' : e ∈ edgeList (b :: t) := by simp [edgeList_cons, he]
            rcases hedges e ((hmem e).1 he') with hd | ⟨_, hh⟩
            · exact hd
            · exact (hs e he hh).elim
          · have hm : (a, b) ∈ edgeList (b :: t) := (hmem _).2 hmark
            rw [edgeList_cons, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | hm
            · exact (hs _ hm rfl).elim
            · have hf := congrArg Prod.fst hm
              simpa [List.getLast?_eq_some_getLast] using congrArg some hf.symm
      exact Or.inr ⟨q, mem_longPaths.2 ⟨hnodup, hrest.1, hhead, hrest.2, hlen⟩, hc⟩
    · refine Or.inl ⟨p, hn, hl, ?_, rfl⟩
      intro e he
      rcases hedges e he with hd | ⟨h₁, h₂⟩
      · exact hd
      · have heq : e = (a, b) := Prod.ext h₁ h₂
        exact (hmark (heq ▸ he)).elim
  · rintro (⟨p, hn, hl, hedges, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, hn, hl, fun e he => Or.inl (hedges e he), rfl⟩
    · obtain ⟨hn, hchain, hhead, hlast, hl⟩ := mem_longPaths.1 hp
      refine ⟨p, hn, hl, ?_, edgeSet_fin_eq _⟩
      cases p with
      | nil => simp at hhead
      | cons x t =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst x
        intro e he
        change e ∈ edgeList (b :: t) at he
        rw [edgeList_cons, List.mem_append, List.mem_singleton] at he
        rcases he with hs | rfl
        · exact Or.inl ((isChain_iff_steps _ _).1 hchain e hs)
        · exact Or.inr ⟨by simpa [List.getLast?_eq_some_getLast] using hlast, rfl⟩

private theorem card_longPaths_image {n : ℕ} (D : RelationOn n) (a b : Fin n) :
    ((longPaths D a b).image edgeSet).card = (longPaths D a b).card := by
  classical
  apply Finset.card_image_of_injOn
  intro p hp q hq he
  obtain ⟨np, _, ap, _, _⟩ := mem_longPaths.1 hp
  obtain ⟨nq, _, aq, _, _⟩ := mem_longPaths.1 hq
  exact edgeSet_inj_of_head np nq ap aq he

theorem ncard_addArc {n : ℕ} (D : RelationOn n) (a b : Fin n) (hab : ¬ D a b) :
    (cycles (addArc D a b)).ncard = (cycles D).ncard + (longPaths D b a).card := by
  classical
  have disj : Disjoint (cycleFinset D) ((longPaths D b a).image edgeSet) := by
    rw [Finset.disjoint_left]
    intro C hC hI
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨_, _, hhead, hlast, _⟩ := mem_longPaths.1 hp
    have hm : (a, b) ∈ edgeList p := by
      cases p with
      | nil => simp at hhead
      | cons x t =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst x
        have ht : (b :: t).getLast (by simp) = a := by
          simpa [List.getLast?_eq_some_getLast] using hlast
        simp [edgeList_cons, ht]
    obtain ⟨q, _, _, hedges, he⟩ := mem_cycleFinset.1 hC
    have hp' : (a, b) ∈ edgeSet p := by simpa [edgeSet] using hm
    rw [he] at hp'
    exact hab (hedges _ (List.mem_toFinset.1 hp'))
  rw [← card_cycleFinset, cycleFinset_addArc_split D a b, Finset.card_union_of_disjoint disj,
    card_longPaths_image, card_cycleFinset]

theorem cycle_with_arc_eq_path_image {n : ℕ} {D : RelationOn n} {a b : Fin n} (hab : D a b) :
    {C ∈ cycleFinset D | (a, b) ∈ C} = (longPaths (deleteArc D a b) b a).image edgeSet := by
  classical
  have he := cycleFinset_addArc_split (deleteArc D a b) a b
  rw [addArc_deleteArc hab] at he
  ext C
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hc, hm⟩
    rcases Finset.mem_union.1 (he ▸ hc) with hn | hp
    · exact ((cycleFinset_edge hn hm).2 ⟨rfl, rfl⟩).elim
    · exact hp
  · intro hc
    refine ⟨he.symm ▸ Finset.mem_union_right _ hc, ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨_, _, hhead, hlast, _⟩ := mem_longPaths.1 hp
    rw [mem_edgeSet]
    cases p with
    | nil => simp at hhead
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst x
      have hl : (b :: t).getLast (by simp) = a := by simpa [List.getLast?_eq_some_getLast] using hlast
      simp [edgeList_cons, hl]

theorem reverse_decreases_iff {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {a b : Fin n} (hab : D a b) :
    (cycles (reverse D a b)).ncard < (cycles D).ncard ↔
      (longPaths (deleteArc D a b) a b).card < (longPaths (deleteArc D a b) b a).card := by
  let E := deleteArc D a b
  have h₁ : ¬ E a b := fun h => h.2 ⟨rfl, rfl⟩
  have hne : a ≠ b := fun he => hD.1 b (he ▸ hab)
  have h₂ : ¬ E b a := fun h => ((hD.2 a b hne).1 hab) h.1
  have hEq : addArc E a b = D := addArc_deleteArc hab
  change (cycles (addArc E b a)).ncard < (cycles D).ncard ↔
    (longPaths E a b).card < (longPaths E b a).card
  have hOld : (cycles D).ncard = (cycles E).ncard + (longPaths E b a).card :=
    (congrArg (fun R => (cycles R).ncard) hEq.symm).trans (ncard_addArc E a b h₁)
  rw [hOld, ncard_addArc E b a h₂]
  omega

def transpose {n : ℕ} (D : RelationOn n) : RelationOn n := fun x y => D y x

def swapEdges {V : Type} (C : Finset (V × V)) : Finset (V × V) :=
  C.map (Equiv.prodComm V V).toEmbedding

@[simp] theorem mem_swapEdges {V : Type} {C : Finset (V × V)} {e : V × V} :
    e ∈ swapEdges C ↔ e.swap ∈ C := by
  unfold swapEdges
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 h
    simpa using hp
  · intro h
    exact Finset.mem_map.2 ⟨e.swap, h, by simp⟩

theorem swapEdges_involution {V : Type} :
    Function.Involutive (swapEdges (V := V)) := by
  intro C
  ext e
  rw [mem_swapEdges, mem_swapEdges, Prod.swap_swap]

private theorem flipCycle_rotate {V : Type} (p : List V) :
    ((p.rotate 1).reverse).rotate 1 = p.reverse := by
  cases p with
  | nil => simp
  | cons x t => simp

private theorem edgeList_flip {V : Type} (p : List V) :
    edgeList (p.rotate 1).reverse = ((edgeList p).map Prod.swap).reverse := by
  unfold edgeList
  rw [flipCycle_rotate, List.zip_swap, List.zip_eq_zipWith, List.zip_eq_zipWith,
    List.reverse_zipWith (by simp [List.length_rotate])]

private theorem edgeSet_flip {V : Type} (p : List V) :
    edgeSet (p.rotate 1).reverse = swapEdges (edgeSet p) := by
  classical
  ext e
  rw [mem_swapEdges]
  simp only [edgeSet, List.mem_toFinset, edgeList_flip, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa using hf
  · intro h
    exact ⟨e.swap, h, by simp⟩

theorem edgeSet_reverse {V : Type} (p : List V) :
    edgeSet p.reverse = swapEdges (edgeSet p) := by
  rw [← flipCycle_rotate p, edgeSet_eq_of_rotate, edgeSet_flip]

theorem swap_mem_transpose {n : ℕ} {D : RelationOn n} {C : Finset (Fin n × Fin n)}
    (h : C ∈ cycleFinset D) : swapEdges C ∈ cycleFinset (transpose D) := by
  obtain ⟨p, hn, hl, hp, rfl⟩ := mem_cycleFinset.1 h
  change ∀ e ∈ edgeList p, D e.1 e.2 at hp
  apply mem_cycleFinset.2
  refine ⟨(p.rotate 1).reverse, List.nodup_reverse.2 (List.nodup_rotate.2 hn),
    by simpa [List.length_rotate] using hl, ?_, ?_⟩
  · intro e he
    change e ∈ edgeList (p.rotate 1).reverse at he
    rw [edgeList_flip, List.mem_reverse, List.mem_map] at he
    obtain ⟨f, hf, rfl⟩ := he
    exact hp f hf
  · simpa only [edgeSet_fin_eq] using (edgeSet_flip p).symm

theorem cycleCount_transpose {n : ℕ} (D : RelationOn n) :
    (cycles (transpose D)).ncard = (cycles D).ncard := by
  classical
  have hIm : (cycleFinset D).image swapEdges = cycleFinset (transpose D) := by
    ext C
    rw [Finset.mem_image]
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact swap_mem_transpose hF
    · intro h
      exact ⟨swapEdges C, swap_mem_transpose h, swapEdges_involution C⟩
  rw [← card_cycleFinset, ← card_cycleFinset, ← hIm,
    Finset.card_image_of_injective _ swapEdges_involution.injective]

theorem transpose_reverse {n : ℕ} (D : RelationOn n) (a b : Fin n) :
    transpose (reverse (transpose D) a b) = reverse D b a := by
  ext x y
  simp only [transpose, reverse]
  tauto

theorem transpose_tournament {n : ℕ} {D : RelationOn n} (hD : IsTournament D) :
    IsTournament (transpose D) :=
  ⟨hD.1, fun x y h => hD.2 y x h.symm⟩

theorem transpose_deleteArc {n : ℕ} (D : RelationOn n) (a b : Fin n) :
    transpose (deleteArc D a b) = deleteArc (transpose D) b a := by
  ext x y
  simp [transpose, deleteArc, and_comm]

theorem longPaths_reverse_transpose {n : ℕ} {D : RelationOn n} {a b : Fin n} {p : List (Fin n)}
    (hp : p ∈ longPaths D a b) : p.reverse ∈ longPaths (transpose D) b a := by
  obtain ⟨hn, hc, hh, hl, hlen⟩ := mem_longPaths.1 hp
  refine mem_longPaths.2 ⟨List.nodup_reverse.2 hn, List.isChain_reverse.2 hc,
    List.head?_reverse.trans hl, ?_, by simpa using hlen⟩
  rw [List.getLast?_eq_head?_reverse, List.reverse_reverse, hh]

end ReidProof

/- CyclicOrders -/
namespace ReidProof

noncomputable def linearizations {V : Type} (c : Cycle V) : Finset (List V) := by
  classical
  exact c.lists.toFinset

@[simp] theorem mem_linearizations {V : Type} {c : Cycle V} {p : List V} :
    p ∈ linearizations c ↔ (p : Cycle V) = c := by
  classical
  simp [linearizations, Cycle.mem_lists_iff_coe_eq]

theorem edgeSet_eq_of_cycle_eq {V : Type} {p q : List V} (h : (p : Cycle V) = q) :
    edgeSet p = edgeSet q := by
  obtain ⟨i, hi⟩ := Cycle.coe_eq_coe.1 h
  rw [← hi, edgeSet_eq_of_rotate]

theorem linearization_with_head {V : Type} {c : Cycle V} (hn : c.Nodup)
    {x : V} (hx : x ∈ c) : ∃! p : List V, (p : Cycle V) = c ∧ p.head? = some x := by
  obtain ⟨q, rfl⟩ := Quotient.exists_rep c
  have hx' := Cycle.mem_coe_iff.1 hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx'
  have hi' := (List.getElem?_eq_some_iff.1 hi).choose
  let p := q.rotate i
  have hrot : (p : Cycle V) = q := Cycle.coe_eq_coe.2 ⟨i, rfl⟩ |>.symm
  have hhead : p.head? = some x := (List.head?_rotate hi').trans hi
  refine ⟨p, ⟨hrot, hhead⟩, ?_⟩
  intro r hr
  have hnq : q.Nodup := Cycle.nodup_coe_iff.1 hn
  have hnp : p.Nodup := List.nodup_rotate.2 hnq
  have hnr : r.Nodup := Cycle.nodup_coe_iff.1 (hr.1.symm ▸ hn)
  exact edgeSet_inj_of_head hnr hnp hr.2 hhead (edgeSet_eq_of_cycle_eq (hr.1.trans hrot.symm))

theorem missing_cycle_edge_is_wrap {V : Type} {D : V → V → Prop} {x : V} {p : List V}
    {e : V × V} (hc : (x :: p).IsChain D) (he : e ∈ edgeList (x :: p)) (hm : ¬ D e.1 e.2) :
    e = ((x :: p).getLast (by simp), x) := by
  rw [edgeList_cons, List.mem_append, List.mem_singleton] at he
  rcases he with he | he
  · exact (hm ((isChain_iff_steps D _).1 hc e he)).elim
  · exact he

theorem directed_linearization_unique_of_missing {V : Type} {D : V → V → Prop}
    {p q : List V} (hn : p.Nodup) (hq : q.Nodup) (heq : (p : Cycle V) = q)
    (hp : p.IsChain D) (hqc : q.IsChain D) {e : V × V} (he : e ∈ edgeList p)
    (hm : ¬ D e.1 e.2) : p = q := by
  have hs := edgeSet_eq_of_cycle_eq heq
  have hqe : e ∈ edgeList q := by
    classical
    have hpe : e ∈ edgeSet p := by simpa [edgeSet] using he
    rw [hs] at hpe
    simpa [edgeSet] using hpe
  cases p with
  | nil => simp [edgeList] at he
  | cons x p =>
    cases q with
    | nil => simp [edgeList] at hqe
    | cons y q =>
      have hx : e.2 = x := congrArg Prod.snd (missing_cycle_edge_is_wrap hp he hm)
      have hy : e.2 = y := congrArg Prod.snd (missing_cycle_edge_is_wrap hqc hqe hm)
      exact edgeSet_inj_of_head (b := e.2) hn hq (by simp [hx]) (by simp [hy]) hs

theorem every_linearization_directed_of_all_edges {V : Type} {D : V → V → Prop}
    {p q : List V} (heq : (p : Cycle V) = q) (hp : ∀ e ∈ edgeList p, D e.1 e.2) :
    q.IsChain D := by
  classical
  have hs := edgeSet_eq_of_cycle_eq heq
  rw [isChain_iff_steps]
  intro e he
  have he' : e ∈ edgeSet q := by
    cases q with
    | nil => simp [steps] at he
    | cons y q => simp [edgeSet, edgeList_cons, he]
  rw [← hs] at he'
  exact hp e (by simpa [edgeSet] using he')

end ReidProof

/- CyclicPatterns -/
namespace ReidProof

section

variable {V : Type}

/-- The three neighbors are the left summand. The right summand contains the remaining
vertices after removing the center. -/
abbrev TriangleVertex (V : Type) := Fin 3 ⊕ V

def coreVertices : List (TriangleVertex V) → List V := List.filterMap (Sum.elim (fun _ => none) some)

def triangleVertices : List (TriangleVertex V) → List (Fin 3) :=
  List.filterMap (Sum.elim some (fun _ => none))

def isCoreVertex : TriangleVertex V → Bool := Sum.elim (fun _ => false) (fun _ => true)

def typeOne (v : Fin 3) (p q : List V) : List (TriangleVertex V) :=
  [Sum.inl (predecessor v), Sum.inl v] ++ p.map Sum.inr ++ [Sum.inl (successor v)] ++ q.map Sum.inr

def typeTwo (v : Fin 3) (p q : List V) : List (TriangleVertex V) :=
  [Sum.inl v] ++ p.map Sum.inr ++ [Sum.inl (successor v), Sum.inl (predecessor v)] ++ q.map Sum.inr

@[simp] theorem coreVertices_append (p q : List (TriangleVertex V)) :
    coreVertices (p ++ q) = coreVertices p ++ coreVertices q := by
  simp [coreVertices]

@[simp] theorem triangleVertices_append (p q : List (TriangleVertex V)) :
    triangleVertices (p ++ q) = triangleVertices p ++ triangleVertices q := by
  simp [triangleVertices]

@[simp] theorem coreVertices_right (p : List V) : coreVertices (p.map Sum.inr) = p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change a :: coreVertices (p.map Sum.inr) = a :: p
    rw [ih]

@[simp] theorem triangleVertices_right (p : List V) : triangleVertices (p.map Sum.inr) = [] := by
  induction p with
  | nil => rfl
  | cons a p ih => exact ih

@[simp] theorem coreVertices_typeOne (v : Fin 3) (p q : List V) :
    coreVertices (typeOne v p q) = p ++ q := by
  simp only [typeOne, coreVertices_append, coreVertices_right]
  change ([] ++ p) ++ [] ++ q = _
  simp

@[simp] theorem coreVertices_typeTwo (v : Fin 3) (p q : List V) :
    coreVertices (typeTwo v p q) = p ++ q := by
  simp only [typeTwo, coreVertices_append, coreVertices_right]
  change ([] ++ p) ++ [] ++ q = _
  simp

@[simp] theorem labels_typeOne (v : Fin 3) (p q : List V) :
    triangleVertices (typeOne v p q) = [predecessor v, v, successor v] := by
  simp only [typeOne, triangleVertices_append, triangleVertices_right]
  rfl

@[simp] theorem labels_typeTwo (v : Fin 3) (p q : List V) :
    triangleVertices (typeTwo v p q) = [v, successor v, predecessor v] := by
  simp only [typeTwo, triangleVertices_append, triangleVertices_right]
  rfl

private theorem core_prefix_before_label (p : List V) (v : Fin 3) (tail : List (TriangleVertex V)) :
    (p.map Sum.inr ++ Sum.inl v :: tail).takeWhile isCoreVertex = p.map Sum.inr := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    change Sum.inr x :: (p.map Sum.inr ++ Sum.inl v :: tail).takeWhile isCoreVertex = _
    rw [ih]
    rfl

theorem typeOne_injective {v w : Fin 3} {p q r s : List V}
    (h : typeOne v p q = typeOne w r s) : v = w ∧ p = r ∧ q = s := by
  have hlabel := congrArg triangleVertices h
  simp only [labels_typeOne, List.cons.injEq] at hlabel
  have hvw := hlabel.2.1
  subst w
  have hrest : p.map Sum.inr ++ Sum.inl (successor v) :: q.map Sum.inr =
      r.map Sum.inr ++ Sum.inl (successor v) :: s.map Sum.inr := by
    unfold typeOne at h
    simp only [List.append_assoc] at h
    exact List.append_cancel_left h
  have hp := congrArg (fun l => l.takeWhile isCoreVertex) hrest
  simp only [core_prefix_before_label] at hp
  have hp' : p = r := List.map_injective_iff.2 Sum.inr_injective hp
  have hcore := congrArg coreVertices h
  simp only [coreVertices_typeOne, hp'] at hcore
  exact ⟨rfl, hp', List.append_cancel_left hcore⟩

theorem typeTwo_injective {v w : Fin 3} {p q r s : List V}
    (h : typeTwo v p q = typeTwo w r s) : v = w ∧ p = r ∧ q = s := by
  have hlabel := congrArg triangleVertices h
  simp only [labels_typeTwo, List.cons.injEq] at hlabel
  obtain rfl := hlabel.1
  have hrest : p.map Sum.inr ++ Sum.inl (successor v) :: Sum.inl (predecessor v) :: q.map Sum.inr =
      r.map Sum.inr ++ Sum.inl (successor v) :: Sum.inl (predecessor v) :: s.map Sum.inr := by
    unfold typeTwo at h
    simp only [List.append_assoc] at h
    exact List.append_cancel_left h
  have hp := congrArg (fun l => l.takeWhile isCoreVertex) hrest
  simp only [core_prefix_before_label] at hp
  have hp' : p = r := List.map_injective_iff.2 Sum.inr_injective hp
  have hcore := congrArg coreVertices h
  simp only [coreVertices_typeTwo, hp'] at hcore
  exact ⟨rfl, hp', List.append_cancel_left hcore⟩

theorem typeOne_ne_typeTwo (v w : Fin 3) (p q r s : List V) (hr : r ≠ []) :
    typeOne v p q ≠ typeTwo w r s := by
  intro he
  cases r with
  | nil => exact (hr rfl).elim
  | cons x r =>
    have hf := congrArg (fun p : List (TriangleVertex V) => p.tail.head?) he
    simp [typeOne, typeTwo] at hf

@[simp] theorem mem_coreVertices {p : List (TriangleVertex V)} {x : V} :
    x ∈ coreVertices p ↔ Sum.inr x ∈ p := by
  induction p with
  | nil => simp [coreVertices]
  | cons v p ih => cases v <;> simp_all [coreVertices]

@[simp] theorem mem_triangleVertices {p : List (TriangleVertex V)} {x : Fin 3} :
    x ∈ triangleVertices p ↔ Sum.inl x ∈ p := by
  induction p with
  | nil => simp [triangleVertices]
  | cons v p ih => cases v <;> simp_all [triangleVertices]

theorem nodup_iff_mixed_projections (p : List (TriangleVertex V)) : p.Nodup ↔
    (triangleVertices p).Nodup ∧ (coreVertices p).Nodup := by
  induction p with
  | nil => simp [triangleVertices, coreVertices]
  | cons v p ih =>
    cases v with
    | inl x =>
      change (Sum.inl x :: p).Nodup ↔ (x :: triangleVertices p).Nodup ∧ (coreVertices p).Nodup
      simp only [List.nodup_cons, mem_triangleVertices, ← and_assoc, ih]
    | inr x =>
      change (Sum.inr x :: p).Nodup ↔ (triangleVertices p).Nodup ∧ (x :: coreVertices p).Nodup
      simp only [List.nodup_cons, mem_coreVertices, ih, and_left_comm]

theorem typeOne_nodup (v : Fin 3) {p q : List V} (hn : (p ++ q).Nodup) : (typeOne v p q).Nodup := by
  rw [nodup_iff_mixed_projections, labels_typeOne, coreVertices_typeOne]
  exact ⟨by fin_cases v <;> decide, hn⟩

theorem typeTwo_nodup (v : Fin 3) {p q : List V} (hn : (p ++ q).Nodup) : (typeTwo v p q).Nodup := by
  rw [nodup_iff_mixed_projections, labels_typeTwo, coreVertices_typeTwo]
  exact ⟨by fin_cases v <;> decide, hn⟩

theorem successor_successor (v : Fin 3) : successor (successor v) = predecessor v := by
  fin_cases v <;> decide

private theorem chain_join_nonempty {A : Type} {R : A → A → Prop} {p q : List A}
    (hpn : p ≠ []) (hqn : q ≠ []) (hp : p.IsChain R) (hq : q.IsChain R)
    (h : R (p.getLast hpn) (q.head hqn)) : (p ++ q).IsChain R := by
  apply hp.append hq
  intro x hx y hy
  have hpx : p.getLast hpn = x := by simpa [List.getLast?_eq_some_getLast hpn] using hx
  have hqy : q.head hqn = y := by simpa [List.head?_eq_some_head hqn] using hy
  simpa only [hpx, hqy] using h

theorem typeOne_chain {D : TriangleVertex V → TriangleVertex V → Prop}
    (htri : ∀ v, D (.inl v) (.inl (successor v))) (v : Fin 3)
    {p q : List V} (hpn : p ≠ []) (hqn : q ≠ [])
    (hp : p.IsChain (fun x y => D (.inr x) (.inr y)))
    (hq : q.IsChain (fun x y => D (.inr x) (.inr y)))
    (h₁ : D (.inl v) (.inr (p.head hpn)))
    (h₂ : D (.inr (p.getLast hpn)) (.inl (successor v)))
    (h₃ : D (.inl (successor v)) (.inr (q.head hqn))) : (typeOne v p q).IsChain D := by
  have hStart : ([Sum.inl (predecessor v), Sum.inl v] : List (TriangleVertex V)).IsChain D := by
    refine List.isChain_cons_cons.2 ⟨?_, List.IsChain.singleton _⟩
    simpa only [successor_predecessor] using htri (predecessor v)
  have hJoin := chain_join_nonempty (by simp : [Sum.inl (predecessor v), Sum.inl v] ≠ [])
    (by simpa using hpn : p.map Sum.inr ≠ []) hStart ((List.isChain_map Sum.inr).2 hp) (by simpa using h₁)
  have hMiddle := chain_join_nonempty (by simp : ([Sum.inl (predecessor v), Sum.inl v] ++ p.map Sum.inr) ≠ [])
    (by simp : [Sum.inl (successor v)] ≠ []) hJoin (List.IsChain.singleton _) (by
      simpa [List.getLast_append_of_ne_nil, hpn] using h₂)
  exact chain_join_nonempty (by simp) (by simpa using hqn) hMiddle
    ((List.isChain_map Sum.inr).2 hq) (by simp [List.getLast_append_of_ne_nil, h₃])

theorem typeTwo_chain {D : TriangleVertex V → TriangleVertex V → Prop}
    (htri : ∀ v, D (.inl v) (.inl (successor v))) (v : Fin 3)
    {p q : List V} (hpn : p ≠ []) (hqn : q ≠ [])
    (hp : p.IsChain (fun x y => D (.inr x) (.inr y)))
    (hq : q.IsChain (fun x y => D (.inr x) (.inr y)))
    (h₁ : D (.inl v) (.inr (p.head hpn)))
    (h₂ : D (.inr (p.getLast hpn)) (.inl (successor v)))
    (h₃ : D (.inl (predecessor v)) (.inr (q.head hqn))) : (typeTwo v p q).IsChain D := by
  have hEnd : ([Sum.inl (successor v), Sum.inl (predecessor v)] : List (TriangleVertex V)).IsChain D := by
    refine List.isChain_cons_cons.2 ⟨?_, List.IsChain.singleton _⟩
    simpa only [successor_successor] using htri (successor v)
  have hJoin := chain_join_nonempty (by simp : [Sum.inl v] ≠ [])
    (by simpa using hpn : p.map Sum.inr ≠ []) (List.IsChain.singleton _) ((List.isChain_map Sum.inr).2 hp)
      (by simpa using h₁)
  have hMiddle := chain_join_nonempty (by simp : ([Sum.inl v] ++ p.map Sum.inr) ≠ [])
    (by simp : [Sum.inl (successor v), Sum.inl (predecessor v)] ≠ []) hJoin hEnd (by
      simpa [List.getLast_append_of_ne_nil, hpn] using h₂)
  exact chain_join_nonempty (by simp) (by simpa using hqn) hMiddle
    ((List.isChain_map Sum.inr).2 hq) (by simp [List.getLast_append_of_ne_nil, h₃])

end

end ReidProof

/- CoreGroups -/
namespace ReidProof

section

variable {V : Type}

def initialBlock (v : Fin 3) (k : Fin 3) : List (Fin 3) :=
  match k.val with
  | 0 => [v]
  | 1 => [predecessor v, v]
  | _ => [successor v, predecessor v, v]

def supplyWord (v : Fin 3) (q : List V) (k : Fin 3) : List (TriangleVertex V) :=
  (initialBlock v k).map Sum.inl ++ q.map Sum.inr

def demandWord (v : Fin 3) (q : List V) (k : Fin 4) : List (TriangleVertex V) :=
  match k.val with
  | 0 => [Sum.inl v] ++ q.map Sum.inr ++ [Sum.inl (predecessor v)]
  | 1 => [Sum.inl v] ++ q.map Sum.inr ++ [Sum.inl (successor v)]
  | 2 => [Sum.inl (predecessor v), Sum.inl v] ++ q.map Sum.inr ++ [Sum.inl (successor v)]
  | _ => [Sum.inl v] ++ q.map Sum.inr ++ [Sum.inl (successor v), Sum.inl (predecessor v)]

private def demandLabels (v : Fin 3) (k : Fin 4) : List (Fin 3) :=
  match k.val with
  | 0 => [v, predecessor v]
  | 1 => [v, successor v]
  | 2 => [predecessor v, v, successor v]
  | _ => [v, successor v, predecessor v]

@[simp] theorem triangleVertices_left (p : List (Fin 3)) :
    triangleVertices (p.map (Sum.inl : Fin 3 → TriangleVertex V)) = p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    change x :: triangleVertices (p.map (Sum.inl : Fin 3 → TriangleVertex V)) = x :: p
    rw [ih]

@[simp] theorem coreVertices_left (p : List (Fin 3)) :
    coreVertices (p.map (Sum.inl : Fin 3 → TriangleVertex V)) = [] := by
  induction p with
  | nil => rfl
  | cons x p ih => exact ih

@[simp] theorem coreVertices_supplyWord (v : Fin 3) (q : List V) (k : Fin 3) :
    coreVertices (supplyWord v q k) = q := by
  simp [supplyWord]

@[simp] theorem coreVertices_demandWord (v : Fin 3) (q : List V) (k : Fin 4) :
    coreVertices (demandWord v q k) = q := by
  fin_cases k <;> simp only [demandWord, coreVertices_append, coreVertices_right] <;>
    change [] ++ q ++ [] = q <;> simp

def initialTriangleVertices (p : List (TriangleVertex V)) : List (Fin 3) :=
  triangleVertices (p.takeWhile (fun x => !isCoreVertex x))

theorem initialTriangleVertices_block (l : List (Fin 3)) (q : List V)
    (r : List (TriangleVertex V)) (hq : q ≠ []) :
    initialTriangleVertices (l.map Sum.inl ++ q.map Sum.inr ++ r) = l := by
  unfold initialTriangleVertices
  rw [List.append_assoc, List.takeWhile_append_of_pos (fun v hv => ?_)]
  · cases q with
    | nil => exact (hq rfl).elim
    | cons x q =>
      change triangleVertices (List.map Sum.inl l ++ []) = l
      simp
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
    rfl

theorem initialTriangleVertices_supplyWord (v : Fin 3) {q : List V} (hq : q ≠ []) (k : Fin 3) :
    initialTriangleVertices (supplyWord v q k) = initialBlock v k := by
  simpa only [supplyWord, List.append_nil] using initialTriangleVertices_block (initialBlock v k) q [] hq

theorem initialTriangleVertices_demandWord_last (v : Fin 3) {q : List V} (hq : q ≠ []) (k : Fin 4) :
    (initialTriangleVertices (demandWord v q k)).getLast? = some v := by
  have h₁ (r : List (TriangleVertex V)) :
      initialTriangleVertices ([Sum.inl v] ++ q.map Sum.inr ++ r) = [v] :=
    initialTriangleVertices_block [v] q r hq
  have h₂ (r : List (TriangleVertex V)) :
      initialTriangleVertices ([Sum.inl (predecessor v), Sum.inl v] ++ q.map Sum.inr ++ r) =
        [predecessor v, v] := initialTriangleVertices_block [predecessor v, v] q r hq
  fin_cases k
  · exact congrArg List.getLast? (h₁ [Sum.inl (predecessor v)])
  · exact congrArg List.getLast? (h₁ [Sum.inl (successor v)])
  · exact congrArg List.getLast? (h₂ [Sum.inl (successor v)])
  · exact congrArg List.getLast? (h₁ [Sum.inl (successor v), Sum.inl (predecessor v)])

theorem supplyWord_key_injective {v v' : Fin 3} {q q' : List V} {k k' : Fin 3}
    (h : supplyWord v q k = supplyWord v' q' k') : v = v' ∧ q = q' ∧ k = k' := by
  have hq : q = q' := by simpa only [coreVertices_supplyWord] using congrArg coreVertices h
  have hlabels : initialBlock v k = initialBlock v' k' := by
    simpa only [supplyWord, triangleVertices_append, triangleVertices_left, triangleVertices_right,
      List.append_nil] using congrArg triangleVertices h
  have hlast (i : Fin 3) (s : Fin 3) : (initialBlock i s).getLast? = some i := by
    fin_cases s <;> rfl
  have hv : v = v' := by simpa only [hlast, Option.some.injEq] using congrArg List.getLast? hlabels
  have hlen (i : Fin 3) (s : Fin 3) : (initialBlock i s).length = s.val + 1 := by fin_cases s <;> rfl
  have hk : k = k' := Fin.ext (Nat.add_right_cancel (by simpa only [hlen] using congrArg List.length hlabels))
  exact ⟨hv, hq, hk⟩

private theorem supplyWord_injective (v : Fin 3) (q : List V) : Function.Injective (supplyWord v q) := by
  intro i j hij
  have h := congrArg (fun p => (triangleVertices p).length) hij
  have hlen (k : Fin 3) : (initialBlock v k).length = k.val + 1 := by fin_cases k <;> rfl
  simp only [supplyWord, triangleVertices_append, triangleVertices_left, triangleVertices_right,
    List.append_nil, hlen] at h
  exact Fin.ext (Nat.add_right_cancel h)

private theorem demandLabels_eq (v : Fin 3) (q : List V) (k : Fin 4) :
    triangleVertices (demandWord v q k) = demandLabels v k := by
  fin_cases k <;> simp only [demandWord, triangleVertices_append, triangleVertices_right] <;> rfl

private theorem demandWord_injective (v : Fin 3) (q : List V) : Function.Injective (demandWord v q) := by
  have h : Function.Injective (demandLabels v) := by fin_cases v <;> decide
  intro i j hij
  exact h (by simpa only [demandLabels_eq] using congrArg triangleVertices hij)

noncomputable def baselineSupply (v : Fin 3) (q : List V) : Finset (List (TriangleVertex V)) := by
  classical
  exact Finset.univ.image (supplyWord v q)

def demandAllowed (D : TriangleVertex V → TriangleVertex V → Prop) (v : Fin 3) (z : V)
    (k : Fin 4) : Prop := if k = 0 then D (.inr z) (.inl (predecessor v))
  else D (.inr z) (.inl (successor v))

noncomputable def baselineDemand (D : TriangleVertex V → TriangleVertex V → Prop)
    (v : Fin 3) (q : List V) (z : V) : Finset (List (TriangleVertex V)) := by
  classical
  exact (Finset.univ.filter (demandAllowed D v z)).image (demandWord v q)

@[simp] theorem card_baselineSupply (v : Fin 3) (q : List V) : (baselineSupply v q).card = 3 := by
  classical
  rw [baselineSupply, Finset.card_image_of_injective _ (supplyWord_injective v q)]
  simp

theorem card_baselineDemand (D : TriangleVertex V → TriangleVertex V → Prop)
    [DecidableRel D] (v : Fin 3) (q : List V) (z : V) : (baselineDemand D v q z).card =
    (if D (.inr z) (.inl (predecessor v)) then (1 : ℕ) else 0) +
      3 * (if D (.inr z) (.inl (successor v)) then 1 else 0) := by
  classical
  rw [baselineDemand, Finset.card_image_of_injective _ (demandWord_injective v q)]
  have hf : (Finset.univ.filter (demandAllowed D v z)).card =
      ∑ k : Fin 4, if demandAllowed D v z k then (1 : ℕ) else 0 :=
    Finset.natCast_card_filter (R := ℕ) _ _
  rw [hf]
  simp only [Fin.sum_univ_four, demandAllowed]
  by_cases hu : D (.inr z) (.inl (predecessor v)) <;> by_cases hw : D (.inr z) (.inl (successor v)) <;>
    simp [hu, hw]

end

end ReidProof

/- Singleton -/
namespace ReidProof

open OMA.S_reid_conjecture_adam_three_arc_connected_tournaments

private theorem longPaths_split {n : ℕ} {D : RelationOn n} {a b : Fin n} {p : List (Fin n)}
    (hp : p ∈ longPaths D a b) : ∃ m : List (Fin n), m ≠ [] ∧ p = a :: (m ++ [b]) := by
  obtain ⟨_, _, hh, ht, hl⟩ := mem_longPaths.1 hp
  cases p with
  | nil => simp at hh
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst x
    have ht' : t.getLast? = some b := by
      cases t with
      | nil => simp at hl
      | cons y t => simpa using ht
    obtain ⟨m, rfl⟩ := List.getLast?_eq_some_iff.1 ht'
    exact ⟨m, by rintro rfl; simp at hl, rfl⟩

private def exchangeEndpoints {V : Type} (a b : V) (p : List V) : List V :=
  b :: (p.tail.dropLast ++ [a])

@[simp] private theorem exchangeEndpoints_split {V : Type} (a b : V) (m : List V) :
    exchangeEndpoints a b (a :: (m ++ [b])) = b :: (m ++ [a]) := by
  simp [exchangeEndpoints]

private theorem exchangeEndpoints_inj {n : ℕ} (D : RelationOn n) (a b : Fin n) :
    Set.InjOn (exchangeEndpoints a b) (longPaths D a b) := by
  intro p hp q hq he
  obtain ⟨m, _, rfl⟩ := longPaths_split hp
  obtain ⟨s, _, rfl⟩ := longPaths_split hq
  have h := congrArg (exchangeEndpoints b a) he
  simpa only [exchangeEndpoints_split] using h

private theorem exchangeEndpoints_perm {V : Type} (a b : V) (m : List V) :
    List.Perm (a :: (m ++ [b])) (b :: (m ++ [a])) := by
  change ((a :: m) ++ [b]).Perm (b :: (m ++ [a]))
  exact (List.perm_append_comm (l₁ := a :: m) (l₂ := [b])).trans
    (List.Perm.cons b (List.perm_append_comm (l₁ := [a]) (l₂ := m)))

theorem reverse_dominant_neighbor {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {a b c : Fin n} (hab : D a b) (hbc : D b c) (hca : D c a)
    (hdom : ∀ z, z ≠ b → D a z → D b z) :
    (cycles (reverse D a b)).ncard < (cycles D).ncard := by
  classical
  rw [reverse_decreases_iff hD hab]
  let E := deleteArc D a b
  let input := longPaths E a b
  let output := longPaths E b a
  let image := input.image (exchangeEndpoints a b)
  let spare := [b, c, a]
  have hne : ∀ x y, D x y → x ≠ y := fun x y h r => hD.1 y (r ▸ h)
  have hnca : ¬ D a c := (hD.2 c a (hne c a hca)).1 hca
  have spareMem : spare ∈ output := by
    have hba := hne a b hab
    have hcb := hne b c hbc
    have hac := hne c a hca
    refine mem_longPaths.2 ⟨?_, ?_, rfl, rfl, by simp [spare]⟩
    · simp [spare, hba.symm, hcb, hac]
    · exact List.isChain_cons_cons.2 ⟨⟨hbc, fun h => hba h.1.symm⟩,
        List.isChain_cons_cons.2 ⟨⟨hca, fun h => hac h.1⟩, List.IsChain.singleton a⟩⟩
  have sub : image ⊆ output.erase spare := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨m, hn, he⟩ := longPaths_split hp
    rw [he] at hp
    rw [he, exchangeEndpoints_split]
    obtain ⟨hnd, hchain, _, _, hlen⟩ := mem_longPaths.1 hp
    have hneA : a ∉ m := fun hm => (List.nodup_cons.1 hnd).1 (List.mem_append_left _ hm)
    have hneB : b ∉ m := by
      have hm := List.disjoint_of_nodup_append (List.nodup_cons.1 hnd).2
      exact fun hb => List.disjoint_left.1 hm hb (by simp)
    let x := m.head hn
    let z := m.getLast hn
    have hxm : x ∈ m := List.head_mem hn
    have hzm : z ∈ m := List.getLast_mem hn
    have hax : E a x := by
      apply hchain.rel_head?
      rw [List.head?_append_of_ne_nil _ hn, List.head?_eq_some_head hn]
      simp [x]
    have hzb : E z b := by
      have hh : (m ++ [b]).IsChain E := hchain.tail
      exact hh.rel_getLast_head_of_append hn (by simp)
    have hbx : E b x := ⟨hdom x (fun hx => hneB (hx ▸ hxm)) hax.1,
      fun hh => hne a b hab hh.1.symm⟩
    have hza : E z a := by
      have hna : z ≠ a := fun h => hneA (h ▸ hzm)
      have hnb : z ≠ b := fun h => hneB (h ▸ hzm)
      refine ⟨(hD.2 z a hna).2 (fun h => ((hD.2 z b hnb).1 hzb.1) (hdom z hnb h)),
        fun h => hna h.1⟩
    have hmiddle : m.IsChain E := hchain.tail.left_of_append
    rw [Finset.mem_erase]
    constructor
    · intro hs
      have hmc : m ++ [a] = [c] ++ [a] := (List.cons_inj_right b).1 hs
      have hm : m = [c] := List.append_cancel_right hmc
      have hxc : x = c := by simp [x, hm]
      exact hnca (hxc ▸ hax.1)
    · refine mem_longPaths.2 ⟨(exchangeEndpoints_perm a b m).nodup_iff.1 hnd, ?_, rfl, ?_, ?_⟩
      · have hfront : (b :: m).IsChain E := hmiddle.cons (by
          intro v hv
          rw [List.head?_eq_some_head hn] at hv
          have hxv : x = v := by simpa [x] using hv
          exact hxv ▸ hbx)
        change ((b :: m) ++ [a]).IsChain E
        apply hfront.append (List.IsChain.singleton a)
        intro v hv w hw
        have hvz : v = z := by
          cases m with
          | nil => exact (hn rfl).elim
          | cons y t =>
            have hv' : (y :: t).getLast hn = v := by
              simpa [List.getLast?_eq_some_getLast] using hv
            exact hv'.symm
        have hwa : w = a := by simpa [eq_comm] using hw
        simpa only [hvz, hwa] using hza
      · exact List.getLast?_eq_some_iff.2 ⟨b :: m, rfl⟩
      · simpa using hlen
  have hsize : image.card = input.card := Finset.card_image_of_injOn (exchangeEndpoints_inj E a b)
  have hcpos : 0 < output.card := Finset.card_pos.mpr ⟨spare, spareMem⟩
  have hle := Finset.card_le_card sub
  rw [hsize, Finset.card_erase_of_mem spareMem] at hle
  change input.card < output.card
  omega

noncomputable def outNeighbors {n : ℕ} (D : RelationOn n) (a : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (D a)

@[simp] theorem mem_outNeighbors {n : ℕ} {D : RelationOn n} {a v : Fin n} :
    v ∈ outNeighbors D a ↔ D a v := by
  classical
  simp [outNeighbors]

theorem outNeighbors_eq_cut {n : ℕ} {D : RelationOn n} (hD : IsTournament D) (a : Fin n) :
    (outNeighbors D a).card = (cut D {a}).card := by
  classical
  have he : (outNeighbors D a).image (fun v => (a, v)) = cut D {a} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, mem_outNeighbors, mem_cut, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨v, hy, rfl, rfl⟩
      exact ⟨rfl, fun h => hD.1 a (h ▸ hy), hy⟩
    · rintro ⟨rfl, _, hy⟩
      exact ⟨y, hy, rfl, rfl⟩
  rw [← he, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

theorem reverse_outdegree_three_source {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {a b : Fin n} (hab : D a b) (ha : (outNeighbors D a).card = 3)
    (hb : 3 ≤ (outNeighbors D b).card)
    (hdom : ∀ z, z ≠ b → D a z → D b z) :
    (cycles (reverse D a b)).ncard < (cycles D).ncard := by
  classical
  have hm : b ∈ outNeighbors D a := mem_outNeighbors.2 hab
  have spare : ∃ c, D b c ∧ ¬ D a c := by
    by_contra! hn
    have hs : outNeighbors D b ⊆ (outNeighbors D a).erase b := by
      intro c hc
      have hbc := mem_outNeighbors.1 hc
      exact Finset.mem_erase.2 ⟨fun he => hD.1 b (he ▸ hbc), mem_outNeighbors.2 (hn c hbc)⟩
    have hl := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem hm, ha] at hl
    omega
  obtain ⟨c, hbc, hac⟩ := spare
  have hne : a ≠ b := fun he => hD.1 b (he ▸ hab)
  have hne' : c ≠ a := fun he => ((hD.2 a b hne).1 hab) (he ▸ hbc)
  exact reverse_dominant_neighbor hD hab hbc ((hD.2 c a hne').2 hac) hdom

theorem classify_triple {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {S : Finset (Fin n)} (hS : S.card = 3) :
    (∃ x ∈ S, ∀ y ∈ S, y ≠ x → D x y) ∨
    (∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S = {x, y, z} ∧ D x y ∧ D y z ∧ D z x) := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.1 hS
  suffices hAux : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z → S = {x, y, z} → D x y →
      (∃ x ∈ S, ∀ y ∈ S, y ≠ x → D x y) ∨
      (∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S = {x, y, z} ∧ D x y ∧ D y z ∧ D z x) by
    by_cases h : D x y
    · exact hAux x y z hxy hxz hyz hset h
    · exact hAux y x z hxy.symm hyz hxz (hset.trans (Finset.insert_comm x y {z}))
        ((hD.2 y x hxy.symm).2 h)
  clear x y z hxy hxz hyz hset
  intro x y z hxy hxz hyz hs h
  by_cases hyzo : D y z
  · by_cases hzxo : D z x
    · exact Or.inr ⟨x, y, z, hxy, hxz, hyz, hs, h, hyzo, hzxo⟩
    · have hxzo := (hD.2 x z hxz).2 hzxo
      left
      refine ⟨x, by simp [hs], ?_⟩
      intro w hw hn
      simp [hs] at hw
      rcases hw with rfl | rfl | rfl
      · exact (hn rfl).elim
      · exact h
      · exact hxzo
  · have hzyo := (hD.2 z y hyz.symm).2 hyzo
    by_cases hxzo : D x z
    · left
      refine ⟨x, by simp [hs], ?_⟩
      intro w hw hn
      simp [hs] at hw
      rcases hw with rfl | rfl | rfl
      · exact (hn rfl).elim
      · exact h
      · exact hxzo
    · have hzxo := (hD.2 z x hxz.symm).2 hxzo
      left
      refine ⟨z, by simp [hs], ?_⟩
      intro w hw hn
      simp [hs] at hw
      rcases hw with rfl | rfl | rfl
      · exact hzxo
      · exact hzyo
      · exact (hn rfl).elim

theorem outdegree_three_split {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {a : Fin n} (ha : (outNeighbors D a).card = 3) (hmin : ∀ b, 3 ≤ (outNeighbors D b).card) :
    (∃ b, D a b ∧ (cycles (reverse D a b)).ncard < (cycles D).ncard) ∨
    (∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ outNeighbors D a = {x, y, z} ∧
      D x y ∧ D y z ∧ D z x) := by
  rcases classify_triple hD ha with ⟨b, hb, hdom⟩ | hcyc
  · exact Or.inl ⟨b, mem_outNeighbors.1 hb,
      reverse_outdegree_three_source hD (mem_outNeighbors.1 hb) ha (hmin b)
        (fun z hz hd => hdom z (mem_outNeighbors.2 hd) hz)⟩
  · exact Or.inr hcyc

end ReidProof

/- CutBounds -/
namespace ReidProof

open OMA.S_reid_conjecture_adam_three_arc_connected_tournaments

noncomputable def cutTails {n : ℕ} (D : RelationOn n) (L : Finset (Fin n)) (a : Fin n) :
    Finset (Fin n × Fin n) := by
  classical
  exact (cut D L).filter (fun e => e.1 = a)

noncomputable def cutHeads {n : ℕ} (D : RelationOn n) (L : Finset (Fin n)) (b : Fin n) :
    Finset (Fin n × Fin n) := by
  classical
  exact (cut D L).filter (fun e => e.2 = b)

noncomputable def inSide {n : ℕ} (D : RelationOn n) (L : Finset (Fin n)) (a : Fin n) :
    Finset (Fin n) := by
  classical
  exact (L.erase a).filter (D · a)

noncomputable def outSide {n : ℕ} (D : RelationOn n) (L : Finset (Fin n)) (b : Fin n) :
    Finset (Fin n) := by
  classical
  exact (L.erase b).filter (D b)

@[simp] theorem mem_cutTails {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)} {a x y : Fin n} :
    (x, y) ∈ cutTails D L a ↔ (x, y) ∈ cut D L ∧ x = a := by
  classical
  simp [cutTails]

@[simp] theorem mem_cutHeads {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)} {b x y : Fin n} :
    (x, y) ∈ cutHeads D L b ↔ (x, y) ∈ cut D L ∧ y = b := by
  classical
  simp [cutHeads]

@[simp] theorem mem_inSide {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)} {a x : Fin n} :
    x ∈ inSide D L a ↔ x ≠ a ∧ x ∈ L ∧ D x a := by
  classical
  simp [inSide, and_assoc]

@[simp] theorem mem_outSide {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)} {b x : Fin n} :
    x ∈ outSide D L b ↔ x ≠ b ∧ x ∈ L ∧ D b x := by
  classical
  simp [outSide, and_assoc]

private theorem move_tail {n : ℕ} (D : RelationOn n) {L : Finset (Fin n)} {a : Fin n}
    (ha : a ∈ L) :
    (cut D (L.erase a)).card + (cutTails D L a).card =
      (cut D L).card + (inSide D L a).card := by
  classical
  let old := cut D L \ cutTails D L a
  let added := (inSide D L a).image (fun x => (x, a))
  have hn : cut D (L.erase a) = old ∪ added := by
    ext ⟨x, y⟩
    by_cases hx : x = a
    · subst x
      simp [old, added]
    by_cases hy : y = a
    · subst y
      simp [old, added, ha, hx]
    · simp [old, added, hx, hy, Ne.symm hy]
  have hd : Disjoint old added := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ ho hn
    have hya : y = a := by
      obtain ⟨z, _, he⟩ := Finset.mem_image.1 hn
      exact (congrArg Prod.snd he).symm
    exact (mem_cut.1 (Finset.mem_sdiff.1 ho).1).2.1 (hya ▸ ha)
  have hs : cutTails D L a ⊆ cut D L := Finset.filter_subset _ _
  rw [hn, Finset.card_union_of_disjoint hd]
  have hadd : added.card = (inSide D L a).card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have hold : old.card = (cut D L).card - (cutTails D L a).card := Finset.card_sdiff_of_subset hs
  have hle := Finset.card_le_card hs
  omega

private theorem move_head {n : ℕ} (D : RelationOn n) {L : Finset (Fin n)} {b : Fin n}
    (hb : b ∉ L) :
    (cut D (insert b L)).card + (cutHeads D L b).card =
      (cut D L).card + (outSide D Lᶜ b).card := by
  classical
  let old := cut D L \ cutHeads D L b
  let added := (outSide D Lᶜ b).image (fun x => (b, x))
  have hn : cut D (insert b L) = old ∪ added := by
    ext ⟨x, y⟩
    by_cases hx : x = b
    · subst x
      simp [old, added, hb, and_assoc]
    by_cases hy : y = b
    · subst y
      simp [old, added, hx, Ne.symm hx]
    · simp [old, added, hx, hy, Ne.symm hx]
  have hd : Disjoint old added := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ ho hn
    have hxb : x = b := by
      obtain ⟨z, _, he⟩ := Finset.mem_image.1 hn
      exact (congrArg Prod.fst he).symm
    exact hb (hxb ▸ (mem_cut.1 (Finset.mem_sdiff.1 ho).1).1)
  have hs : cutHeads D L b ⊆ cut D L := Finset.filter_subset _ _
  rw [hn, Finset.card_union_of_disjoint hd]
  have hadd : added.card = (outSide D Lᶜ b).card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have hold : old.card = (cut D L).card - (cutHeads D L b).card := Finset.card_sdiff_of_subset hs
  have hle := Finset.card_le_card hs
  omega

theorem min_cut_tail_degree {n k : ℕ} {D : RelationOn n} (hconn : IsArcConnected D k)
    {L : Finset (Fin n)} (hcut : (cut D L).card = k) {a : Fin n} (ha : a ∈ L)
    (hL : (L.erase a).Nonempty) : (cutTails D L a).card ≤ (inSide D L a).card := by
  obtain ⟨x, hx⟩ := hL
  have hh := cut_lower hconn hx (show a ∉ L.erase a by simp)
  have he := move_tail D ha
  omega

theorem min_cut_head_degree {n k : ℕ} {D : RelationOn n} (hconn : IsArcConnected D k)
    {L : Finset (Fin n)} (hcut : (cut D L).card = k) {b : Fin n} (hb : b ∉ L)
    (hR : (Lᶜ.erase b).Nonempty) : (cutHeads D L b).card ≤ (outSide D Lᶜ b).card := by
  obtain ⟨y, hy⟩ := hR
  have hh := cut_lower hconn (show b ∈ insert b L by simp)
    (show y ∉ insert b L by simpa using hy)
  have he := move_head D hb
  omega

theorem cut_outdegree_lower {n k : ℕ} {D : RelationOn n} (hconn : IsArcConnected D k)
    {a b : Fin n} (hab : a ≠ b) : k ≤ (cut D {a}).card :=
  cut_lower hconn (show a ∈ ({a} : Finset (Fin n)) by simp)
    (show b ∉ ({a} : Finset (Fin n)) by simpa using hab.symm)

theorem transpose_cut {n : ℕ} (D : RelationOn n) (L : Finset (Fin n)) :
    cut (transpose D) Lᶜ = swapEdges (cut D L) := by
  ext ⟨x, y⟩
  simp [transpose, and_left_comm]

theorem card_transpose_cut {n : ℕ} (D : RelationOn n) (L : Finset (Fin n)) :
    (cut (transpose D) Lᶜ).card = (cut D L).card := by
  simp [transpose_cut, swapEdges]

end ReidProof

/- PathBounds -/
namespace ReidProof

noncomputable def pathsEnding {n : ℕ} (D : RelationOn n) (S : Finset (Fin n))
    (y : Fin n) : Finset (List (Fin n)) := by
  classical
  exact (simpleLists (Fin n)).filter (fun p => p.IsChain D ∧ p.getLast? = some y ∧ ∀ v ∈ p, v ∈ S)

@[simp] theorem mem_pathsEnding {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)}
    {y : Fin n} {p : List (Fin n)} :
    p ∈ pathsEnding D S y ↔ p.Nodup ∧ p.IsChain D ∧ p.getLast? = some y ∧ ∀ v ∈ p, v ∈ S := by
  classical
  simp [pathsEnding]

theorem pathsIn_subset_ending {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)} {x y : Fin n} :
    pathsIn D S x y ⊆ pathsEnding D S y := by
  intro p hp
  obtain ⟨⟨hn, hc⟩, _, hl, hs⟩ := mem_pathsIn.1 hp
  exact mem_pathsEnding.2 ⟨hn, hc, hl, hs⟩

theorem pathsEnding_ge_inSide {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)} {y : Fin n}
    (hy : y ∈ S) : (inSide D S y).card + 1 ≤ (pathsEnding D S y).card := by
  classical
  let pairs := (inSide D S y).image (fun x => [x, y])
  have hsingle : [y] ∉ pairs := by
    intro h
    obtain ⟨x, _, he⟩ := Finset.mem_image.1 h
    simp at he
  have sub : insert [y] pairs ⊆ pathsEnding D S y := by
    intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · simp [hy]
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hxy, hxs, hdx⟩ := mem_inSide.1 hx
      simp [hxy, hxs, hdx, hy]
  have hc : pairs.card = (inSide D S y).card := Finset.card_image_of_injective _ (by
    intro x z he
    simpa using congrArg List.head? he)
  simpa [Finset.card_insert_of_notMem hsingle, hc] using Finset.card_le_card sub

theorem pathsIn_same {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)} {y : Fin n} (hy : y ∈ S) :
    pathsIn D S y y = {[y]} := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨⟨hn, _⟩, hh, hl, _⟩ := mem_pathsIn.1 hp
    cases p with
    | nil => simp at hh
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst x
      cases t with
      | nil => simp
      | cons a s =>
        have hlast : (a :: s).getLast (by simp) = y := by
          simpa [List.getLast?_eq_some_getLast] using hl
        exact ((List.nodup_cons.1 hn).1 (hlast ▸ List.getLast_mem (l := a :: s) (by simp))).elim
  · intro hp
    obtain rfl := Finset.mem_singleton.1 hp
    simp [IsPath, hy]

theorem pathsIn_first_le_half {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)} {x y : Fin n}
    (hy : y ∈ S) (htwo : 2 ≤ (pathsEnding D S y).card) :
    2 * (pathsIn D S x y).card ≤ (pathsEnding D S y).card := by
  classical
  by_cases hxy : x = y
  · subst x
    simpa [pathsIn_same hy] using htwo
  let source := pathsIn D S x y
  let removed := source.image List.tail
  have htail : ∀ p ∈ source, p.tail ∈ pathsEnding D S y ∧ p.tail.head? ≠ some x := by
    intro p hp
    obtain ⟨⟨hn, hc⟩, hh, hl, hs⟩ := mem_pathsIn.1 hp
    cases p with
    | nil => simp at hh
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst a
      cases t with
      | nil =>
        have he : x = y := by simpa using hl
        exact (hxy he).elim
      | cons a t =>
        obtain ⟨hnot, hnd⟩ := List.nodup_cons.1 hn
        have ha : a ≠ x := fun he => hnot (he ▸ List.mem_cons_self)
        exact ⟨mem_pathsEnding.2 ⟨hnd, hc.tail, by simpa using hl,
            fun v hv => hs v (List.mem_cons_of_mem _ hv)⟩, by simp [ha]⟩
  have hcard : removed.card = source.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq ht
    have hph := (mem_pathsIn.1 hp).2.1
    have hqh := (mem_pathsIn.1 hq).2.1
    cases p with
    | nil => simp at hph
    | cons a p =>
      cases q with
      | nil => simp at hqh
      | cons b q =>
        simp only [List.head?_cons, Option.some.injEq] at hph hqh
        subst a b
        exact congrArg (x :: ·) (show p = q from ht)
  have hdisj : Disjoint source removed := by
    rw [Finset.disjoint_left]
    intro p hs hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hr
    exact (htail q hq).2 (mem_pathsIn.1 hs).2.1
  have hsub : source ∪ removed ⊆ pathsEnding D S y := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact pathsIn_subset_ending hp
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact (htail q hq).1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcard] at hle
  exact (by omega : 2 * source.card ≤ (pathsEnding D S y).card)

noncomputable def pathsStarting {n : ℕ} (D : RelationOn n) (S : Finset (Fin n))
    (x : Fin n) : Finset (List (Fin n)) := by
  classical
  exact (pathsEnding (transpose D) S x).image List.reverse

private theorem last_reverse {V : Type} (p : List V) : p.reverse.getLast? = p.head? := by
  rw [List.getLast?_eq_head?_reverse, List.reverse_reverse]

@[simp] theorem mem_pathsStarting {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)}
    {x : Fin n} {p : List (Fin n)} :
    p ∈ pathsStarting D S x ↔ p.Nodup ∧ p.IsChain D ∧ p.head? = some x ∧ ∀ v ∈ p, v ∈ S := by
  classical
  have he : p ∈ pathsStarting D S x ↔ p.reverse ∈ pathsEnding (transpose D) S x := by
    rw [pathsStarting, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa using hq
    · intro hp
      exact ⟨p.reverse, hp, List.reverse_reverse p⟩
  rw [he, mem_pathsEnding, List.nodup_reverse, List.isChain_reverse, last_reverse]
  simp [transpose]

theorem card_pathsIn_transpose {n : ℕ} (D : RelationOn n) (S : Finset (Fin n)) (x y : Fin n) :
    (pathsIn (transpose D) S x y).card = (pathsIn D S y x).card := by
  classical
  have he : (pathsIn D S y x).image List.reverse = pathsIn (transpose D) S x y := by
    ext p
    have hm : p ∈ (pathsIn D S y x).image List.reverse ↔ p.reverse ∈ pathsIn D S y x := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩
        simpa using hq
      · intro hp
        exact ⟨p.reverse, hp, List.reverse_reverse p⟩
    rw [hm, mem_pathsIn, mem_pathsIn, IsPath, IsPath, List.nodup_reverse, List.isChain_reverse,
      List.head?_reverse, last_reverse]
    simp only [and_left_comm, List.mem_reverse]
    rfl
  rw [← he, Finset.card_image_of_injective _ List.reverse_injective]

theorem pathsStarting_ge_outSide {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ S) : (outSide D S x).card + 1 ≤ (pathsStarting D S x).card := by
  classical
  have he : outSide D S x = inSide (transpose D) S x := by
    ext y
    simp [transpose]
  rw [he, pathsStarting, Finset.card_image_of_injective _ List.reverse_injective]
  exact pathsEnding_ge_inSide hx

theorem pathsIn_last_le_half {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ S) (htwo : 2 ≤ (pathsStarting D S x).card) :
    2 * (pathsIn D S x y).card ≤ (pathsStarting D S x).card := by
  classical
  rw [pathsStarting, Finset.card_image_of_injective _ List.reverse_injective] at htwo ⊢
  simpa only [card_pathsIn_transpose] using pathsIn_first_le_half (D := transpose D) (x := y) hx htwo

theorem path_append_recover {V : Type} {S : Finset V} {l r l' r' : List V}
    (hl : ∀ v ∈ l, v ∈ S) (hr : ∀ v ∈ r, v ∉ S)
    (hl' : ∀ v ∈ l', v ∈ S) (hr' : ∀ v ∈ r', v ∉ S)
    (he : l ++ r = l' ++ r') : l = l' ∧ r = r' := by
  classical
  have recover (qs rs : List V) (hq : ∀ v ∈ qs, v ∈ S) (hs : ∀ v ∈ rs, v ∉ S) :
      (qs ++ rs).takeWhile (fun v => decide (v ∈ S)) = qs := by
    rw [List.takeWhile_append_of_pos (fun v hv => by simpa using hq v hv)]
    cases rs with
    | nil => simp
    | cons a t =>
      have ha := hs a List.mem_cons_self
      simp [ha]
  have hlr := congrArg (List.takeWhile (fun v => decide (v ∈ S))) he
  rw [recover l r hl hr, recover l' r' hl' hr'] at hlr
  exact ⟨hlr, List.append_cancel_left (hlr ▸ he)⟩

theorem pathsEnding_two_starts_lt {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)}
    {x z y : Fin n} (hxz : x ≠ z) {p : List (Fin n)} (hp : p ∈ pathsEnding D S y)
    (hpx : p.head? ≠ some x) (hpz : p.head? ≠ some z) :
    (pathsIn D S x y).card + (pathsIn D S z y).card + 1 ≤ (pathsEnding D S y).card := by
  classical
  let first := pathsIn D S x y
  let second := pathsIn D S z y
  have hd : Disjoint first second := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    exact hxz (Option.some.inj ((mem_pathsIn.1 hq).2.1.symm.trans (mem_pathsIn.1 hq').2.1))
  have hno : p ∉ first ∪ second := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hpx (mem_pathsIn.1 h).2.1
    · exact hpz (mem_pathsIn.1 h).2.1
  have hsub : insert p (first ∪ second) ⊆ pathsEnding D S y := by
    intro q hq
    rw [Finset.mem_insert, Finset.mem_union] at hq
    rcases hq with rfl | h | h
    · exact hp
    · exact pathsIn_subset_ending h
    · exact pathsIn_subset_ending h
  simpa [Finset.card_insert_of_notMem hno, Finset.card_union_of_disjoint hd, first, second] using
    Finset.card_le_card hsub

theorem pathsEnding_spare_singleton {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)}
    {x z y : Fin n} (hy : y ∈ S) (hxz : x ≠ z) (hyx : y ≠ x) (hyz : y ≠ z) :
    (pathsIn D S x y).card + (pathsIn D S z y).card + 1 ≤ (pathsEnding D S y).card :=
  pathsEnding_two_starts_lt hxz (p := [y]) (by simp [hy]) (by simp [hyx]) (by simp [hyz])

theorem pathsEnding_spare_predecessor {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)}
    {x y : Fin n} (hy : y ∈ S) (hxy : x ≠ y) (hdeg : 2 ≤ (inSide D S y).card) :
    (pathsIn D S x y).card + (pathsIn D S y y).card + 1 ≤ (pathsEnding D S y).card := by
  classical
  have hn : ∃ z ∈ inSide D S y, z ≠ x := by
    by_contra! h
    have hsub : inSide D S y ⊆ {x} := by
      intro z hz
      exact Finset.mem_singleton.2 (h z hz)
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  obtain ⟨z, hz, hzx⟩ := hn
  obtain ⟨hzy, hzS, hD⟩ := mem_inSide.1 hz
  exact pathsEnding_two_starts_lt hxy (p := [z, y]) (by simp [hzy, hzS, hy, hD])
    (by simp [hzx]) (by simp [hzy])

theorem pathsIn_empty_of_two_total {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)}
    {a b : Fin n} (ha : a ∈ S) (hne : a ≠ b) (hb : 2 ≤ (inSide D S b).card)
    (htotal : (pathsEnding D S a).card = 2) : (pathsIn D S b a).card = 0 := by
  classical
  apply Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 ?_)
  intro p hp
  obtain ⟨⟨hn, hc⟩, hh, hl, hs⟩ := mem_pathsIn.1 hp
  have hpEnd := pathsIn_subset_ending hp
  have hsEnd : [a] ∈ pathsEnding D S a := by simp [ha]
  have hlarge {q r : List (Fin n)} (hq : q ∈ pathsEnding D S a) (hr : r ∈ pathsEnding D S a)
      (hqs : q ≠ [a]) (hrs : r ≠ [a]) (hqr : q ≠ r) : False := by
    have hsub : ({q, r, [a]} : Finset (List (Fin n))) ⊆ pathsEnding D S a := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact hq
      · exact hr
      · exact hsEnd
    have hcard : ({q, r, [a]} : Finset (List (Fin n))).card = 3 :=
      Finset.card_eq_three.2 ⟨q, r, [a], hqr, hqs, hrs, rfl⟩
    have hle := Finset.card_le_card hsub
    rw [hcard, htotal] at hle
    omega
  have hmin : 2 ≤ p.length := by
    cases p with
    | nil => simp at hh
    | cons x p =>
      cases p with
      | nil =>
        have hxb : x = b := by simpa using hh
        have hxa : x = a := by simpa using hl
        exact (hne (hxa.symm.trans hxb)).elim
      | cons y p => simp
  by_cases hlen : 3 ≤ p.length
  · have hlast : p.tail.getLast? = some a := by
      cases p with
      | nil => simp at hlen
      | cons x p =>
        cases p with
        | nil => simp at hlen
        | cons y p => simpa using hl
    have htailEnd : p.tail ∈ pathsEnding D S a := mem_pathsEnding.2 ⟨hn.tail, hc.tail, hlast,
      fun v hv => hs v (List.mem_of_mem_tail hv)⟩
    have htailLen : 2 ≤ p.tail.length := by rw [List.length_tail]; omega
    exact hlarge hpEnd htailEnd (fun he => by simp [he] at hmin)
      (fun he => by simp [he] at htailLen)
      (fun he => by
        have hh' := congrArg List.length he
        rw [List.length_tail] at hh'
        omega)
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 (show p.length = 2 by omega)
    simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
    subst x y
    have hba := (List.isChain_cons_cons.1 hc).1
    obtain ⟨c, hc', hca⟩ : ∃ c ∈ inSide D S b, c ≠ a := by
      by_contra! h
      have hsub : inSide D S b ⊆ {a} := fun v hv => Finset.mem_singleton.2 (h v hv)
      have hle := Finset.card_le_card hsub
      simp at hle
      omega
    obtain ⟨hcb, hcS, hcD⟩ := mem_inSide.1 hc'
    have hbS := hs b (by simp)
    have hcEnd : [c, b, a] ∈ pathsEnding D S a := by simp [hcb, hca, hne.symm, hcD, hba, hcS, hbS, ha]
    exact hlarge hpEnd hcEnd (by simp) (by simp) (by simp)

end ReidProof

/- SingletonCounts -/
namespace ReidProof

open OMA.S_reid_conjecture_adam_three_arc_connected_tournaments

noncomputable def incoming {n : ℕ} (D : RelationOn n) (a : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (D · a)

@[simp] theorem mem_incoming {n : ℕ} {D : RelationOn n} {a c : Fin n} :
    c ∈ incoming D a ↔ D c a := by
  classical
  simp [incoming]

noncomputable def positivePaths {V : Type} [Fintype V] (D : V → V → Prop) (S I J : Finset V) :
    Finset (List V) := by
  classical
  exact I.biUnion (fun x => J.biUnion (fun y => (pathsIn D S x y).filter (fun p => 2 ≤ p.length)))

@[simp] theorem mem_positivePaths {V : Type} [Fintype V] {D : V → V → Prop} {S I J : Finset V}
    {p : List V} : p ∈ positivePaths D S I J ↔ ∃ x ∈ I, ∃ y ∈ J,
      p ∈ pathsIn D S x y ∧ 2 ≤ p.length := by
  classical
  simp only [positivePaths, Finset.mem_biUnion, Finset.mem_filter]

private theorem no_center {n : ℕ} (D : RelationOn n) (a b : Fin n) (p : List (Fin n))
    (h : a ∉ p) : p.IsChain D ↔ p.IsChain (deleteArc D a b) := by
  constructor
  · intro hc
    exact hc.imp_of_mem_imp fun x y hx _ he => ⟨he, fun hh => h (hh.1 ▸ hx)⟩
  · intro hc
    exact hc.imp (fun _ _ he => he.1)

theorem singleton_destroyed_paths {n : ℕ} {D : RelationOn n} {a b : Fin n} :
    longPaths (deleteArc D a b) b a =
      (positivePaths D (Finset.univ.erase a) {b} (incoming D a)).image (· ++ [a]) := by
  classical
  ext p
  rw [Finset.mem_image]
  constructor
  · intro hp
    obtain ⟨hn, hc, hh, hl, hlen⟩ := mem_longPaths.1 hp
    obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.1 hl
    have hq : 2 ≤ q.length := by simp only [List.length_append, List.length_singleton] at hlen; omega
    have hne : q ≠ [] := by rintro rfl; simp at hq
    have hh' : q.head? = some b := by simpa [List.head?_append_of_ne_nil _ hne] using hh
    have ha : a ∉ q := fun h => List.disjoint_left.1 (List.disjoint_of_nodup_append hn) h (by simp)
    have hlast : D (q.getLast hne) a := (hc.rel_getLast_head_of_append hne (by simp)).1
    refine ⟨q, mem_positivePaths.2 ⟨b, by simp, q.getLast hne, mem_incoming.2 hlast, ?_, hq⟩, rfl⟩
    exact mem_pathsIn.2 ⟨⟨(List.nodup_append'.1 hn).1, (no_center D a b q ha).2 hc.left_of_append⟩,
      hh', List.getLast?_eq_some_getLast hne, fun v hv => by simp [show v ≠ a from fun he => ha (he ▸ hv)]⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, hx, y, hy, hp, hlen⟩ := mem_positivePaths.1 hq
    have hxb := Finset.mem_singleton.1 hx
    subst x
    obtain ⟨⟨hn, hc⟩, hh, hl, hs⟩ := mem_pathsIn.1 hp
    have hne : q ≠ [] := by rintro rfl; simp at hlen
    have ha : a ∉ q := fun h => (Finset.mem_erase.1 (hs a h)).1 rfl
    have hnd : (q ++ [a]).Nodup := hn.append (by simp) (by simpa [List.disjoint_left] using ha)
    refine mem_longPaths.2 ⟨hnd, ?_, (List.head?_append_of_ne_nil _ hne).trans hh,
      List.getLast?_eq_some_iff.2 ⟨q, rfl⟩, by simpa using hlen⟩
    apply ((no_center D a b q ha).1 hc).append (List.IsChain.singleton a)
    intro v hv w hw
    have hyv : y = v := by simpa [hl] using hv
    have haw : a = w := by simpa using hw
    subst v w
    exact ⟨mem_incoming.1 hy, fun he => (Finset.mem_erase.1 (hs y (List.mem_of_mem_getLast? (by simp [hl])))).1 he.1⟩

theorem singleton_created_paths {n : ℕ} {D : RelationOn n} {a b : Fin n} :
    longPaths (deleteArc D a b) a b =
      (positivePaths D (Finset.univ.erase a) ((outNeighbors D a).erase b) {b}).image (a :: ·) := by
  classical
  ext p
  rw [Finset.mem_image]
  constructor
  · intro hp
    obtain ⟨hn, hc, hh, hl, hlen⟩ := mem_longPaths.1 hp
    cases p with
    | nil => simp at hh
    | cons x q =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst x
      have hq : 2 ≤ q.length := by simpa using hlen
      have hne : q ≠ [] := by rintro rfl; simp at hq
      have ha : a ∉ q := (List.nodup_cons.1 hn).1
      have hqHead : a :: q = [a] ++ q := rfl
      have hfirst : deleteArc D a b a (q.head hne) :=
        (hqHead ▸ hc).rel_getLast_head_of_append (by simp) hne
      have hl' : q.getLast? = some b := by
        rw [hqHead, List.getLast?_append_of_ne_nil _ hne] at hl
        exact hl
      refine ⟨q, mem_positivePaths.2 ⟨q.head hne,
        Finset.mem_erase.2 ⟨fun he => hfirst.2 ⟨rfl, he⟩, mem_outNeighbors.2 hfirst.1⟩,
        b, by simp, ?_, hq⟩, rfl⟩
      exact mem_pathsIn.2 ⟨⟨(List.nodup_cons.1 hn).2, (no_center D a b q ha).2 hc.tail⟩,
        List.head?_eq_some_head hne, hl', fun v hv => by simp [show v ≠ a from fun he => ha (he ▸ hv)]⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, hx, y, hy, hp, hlen⟩ := mem_positivePaths.1 hq
    have hyb := Finset.mem_singleton.1 hy
    subst y
    obtain ⟨⟨hn, hc⟩, hh, hl, hs⟩ := mem_pathsIn.1 hp
    have hne : q ≠ [] := by rintro rfl; simp at hlen
    have ha : a ∉ q := fun h => (Finset.mem_erase.1 (hs a h)).1 rfl
    refine mem_longPaths.2 ⟨List.nodup_cons.2 ⟨ha, hn⟩, ?_, rfl, ?_, by simpa using hlen⟩
    · apply ((no_center D a b q ha).1 hc).cons
      intro v hv
      have hxv : x = v := by simpa [hh] using hv
      subst v
      exact ⟨mem_outNeighbors.1 (Finset.mem_erase.1 hx).2, fun he => (Finset.mem_erase.1 hx).1 he.2⟩
    · change ([a] ++ q).getLast? = some b
      rwa [List.getLast?_append_of_ne_nil _ hne]

theorem singleton_reverse_iff {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {a b : Fin n} (hab : D a b) :
    (cycles (reverse D a b)).ncard < (cycles D).ncard ↔
    (positivePaths D (Finset.univ.erase a) ((outNeighbors D a).erase b) {b}).card <
      (positivePaths D (Finset.univ.erase a) {b} (incoming D a)).card := by
  classical
  rw [reverse_decreases_iff hD hab, singleton_created_paths, singleton_destroyed_paths,
    Finset.card_image_of_injective _ (fun _ _ h => (List.cons_inj_right a).1 h),
    Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_right h)]

theorem positivePaths_card_by_first {V : Type} [Fintype V] (D : V → V → Prop) (S B C : Finset V) :
    (positivePaths D S B C).card = ∑ b ∈ B, (positivePaths D S {b} C).card := by
  classical
  have he : positivePaths D S B C = B.biUnion (fun b => positivePaths D S {b} C) := by
    ext p
    simp only [mem_positivePaths, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left]
  have hd : (B : Set V).PairwiseDisjoint (fun b => positivePaths D S {b} C) := by
    intro x _ y _ hne
    change Disjoint (positivePaths D S {x} C) (positivePaths D S {y} C)
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨a, ha, _, _, hd, _⟩ := mem_positivePaths.1 hp
    obtain ⟨b, hb, _, _, he, _⟩ := mem_positivePaths.1 hq
    obtain rfl := Finset.mem_singleton.1 ha
    obtain rfl := Finset.mem_singleton.1 hb
    exact hne (Option.some.inj ((mem_pathsIn.1 hd).2.1.symm.trans (mem_pathsIn.1 he).2.1))
  rw [he, Finset.card_biUnion hd]

theorem positivePaths_card_by_last {V : Type} [Fintype V] (D : V → V → Prop) (S B C : Finset V) :
    (positivePaths D S B C).card = ∑ c ∈ C, (positivePaths D S B {c}).card := by
  classical
  have he : positivePaths D S B C = C.biUnion (fun c => positivePaths D S B {c}) := by
    ext p
    simp only [mem_positivePaths, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨b, hb, c, hc, h, hl⟩
      exact ⟨c, hc, b, hb, h, hl⟩
    · rintro ⟨c, hc, b, hb, h, hl⟩
      exact ⟨b, hb, c, hc, h, hl⟩
  have hd : (C : Set V).PairwiseDisjoint (fun c => positivePaths D S B {c}) := by
    intro x _ y _ hne
    change Disjoint (positivePaths D S B {x}) (positivePaths D S B {y})
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨_, _, a, ha, hd, _⟩ := mem_positivePaths.1 hp
    obtain ⟨_, _, b, hb, he, _⟩ := mem_positivePaths.1 hq
    obtain rfl := Finset.mem_singleton.1 ha
    obtain rfl := Finset.mem_singleton.1 hb
    exact hne (Option.some.inj ((mem_pathsIn.1 hd).2.2.1.symm.trans (mem_pathsIn.1 he).2.2.1))
  rw [he, Finset.card_biUnion hd]

theorem positivePaths_erase_target {n : ℕ} (D : RelationOn n) (S B : Finset (Fin n)) (b : Fin n) :
    positivePaths D S (B.erase b) {b} = positivePaths D S B {b} := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, y, hy, hpath, hl⟩ := mem_positivePaths.1 hp
    exact mem_positivePaths.2 ⟨x, (Finset.mem_erase.1 hx).2, y, hy, hpath, hl⟩
  · intro hp
    obtain ⟨x, hx, y, hy, hpath, hl⟩ := mem_positivePaths.1 hp
    have hyb := Finset.mem_singleton.1 hy
    subst y
    have hne : x ≠ b := by
      intro he
      subst x
      have hhead := (mem_pathsIn.1 hpath).2.1
      have hb := (mem_pathsIn.1 hpath).2.2.2 b (List.mem_of_head? hhead)
      rw [pathsIn_same hb, Finset.mem_singleton] at hpath
      subst p
      simp at hl
    exact mem_positivePaths.2 ⟨x, Finset.mem_erase.2 ⟨hne, hx⟩, b, by simp, hpath, hl⟩

theorem singleton_improves_of_total_paths {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    (a : Fin n)
    (h : (positivePaths D (Finset.univ.erase a) (outNeighbors D a) (outNeighbors D a)).card <
      (positivePaths D (Finset.univ.erase a) (outNeighbors D a) (incoming D a)).card) :
    ∃ b, D a b ∧ (cycles (reverse D a b)).ncard < (cycles D).ncard := by
  rw [positivePaths_card_by_last D _ _ (outNeighbors D a),
    positivePaths_card_by_first D _ _ (incoming D a)] at h
  by_contra! hn
  refine (not_le_of_gt h) (Finset.sum_le_sum fun b hb => ?_)
  have hab := mem_outNeighbors.1 hb
  have hge := Nat.le_of_not_gt (fun hf => (not_lt_of_ge (hn b hab))
    ((singleton_reverse_iff hD hab).2 hf))
  rw [positivePaths_erase_target] at hge
  exact hge

end ReidProof

/- CyclicInputs -/
namespace ReidProof

section

variable {V : Type}

def splitWord (x y z : Fin 3) (p q : List V) : List (TriangleVertex V) :=
  [Sum.inl x] ++ p.map Sum.inr ++ [Sum.inl y] ++ q.map Sum.inr ++ [Sum.inl z]

theorem eq_core_map_of_no_triangleVertices {p : List (TriangleVertex V)} (h : triangleVertices p = []) :
    p = (coreVertices p).map Sum.inr := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases x with
    | inl x =>
      change x :: triangleVertices p = [] at h
      simp at h
    | inr x =>
      change triangleVertices p = [] at h
      change Sum.inr x :: p = Sum.inr x :: (coreVertices p).map Sum.inr
      exact congrArg (Sum.inr x :: ·) (ih h)

private theorem outer_labels (p : List (TriangleVertex V)) (x z : Fin 3)
    (hp : 2 ≤ p.length) (hh : p.head? = some (.inl x)) (hl : p.getLast? = some (.inl z)) :
    ∃ q : List (TriangleVertex V), p = .inl x :: (q ++ [.inl z]) := by
  cases p with
  | nil => simp at hp
  | cons v p =>
    have hv : v = Sum.inl x := by simpa using hh
    subst v
    have htail : p.getLast? = some (.inl z) := by
      cases p with
      | nil => simp at hp
      | cons y t => simpa using hl
    obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.1 htail
    exact ⟨q, congrArg (Sum.inl x :: ·) hq⟩

private theorem middle_label_length {p : List (TriangleVertex V)} {x z : Fin 3}
    (hn : (Sum.inl x :: (p ++ [.inl z])).Nodup) : (triangleVertices p).length ≤ 1 := by
  classical
  have hn' := (nodup_iff_mixed_projections _).1 hn |>.1
  change (x :: triangleVertices (p ++ [Sum.inl z])).Nodup at hn'
  rw [triangleVertices_append] at hn'
  change (x :: (triangleVertices p ++ [z])).Nodup at hn'
  have hbound := Finset.card_le_card (Finset.subset_univ ((x :: (triangleVertices p ++ [z])).toFinset))
  rw [List.toFinset_card_of_nodup hn', Finset.card_univ, Fintype.card_fin] at hbound
  simp only [List.length_cons, List.length_append] at hbound
  omega

private theorem choose_other_label {x y : Fin 3} (hne : y ≠ x) :
    y = predecessor x ∨ y = successor x := by
  fin_cases x <;> fin_cases y <;> first | exact (hne rfl).elim | decide

private theorem three_distinct_completion {x y z : Fin 3} (h : [x, y, z].Nodup)
    (hs : y = successor x) : z = predecessor x := by
  subst y
  exact (show ∀ x z : Fin 3, [x, successor x, z].Nodup → z = predecessor x by decide) x z h

theorem triangle_input_shapes {D : TriangleVertex V → TriangleVertex V → Prop}
    (htri : ∀ i j, D (.inl i) (.inl j) ↔ j = successor i)
    {p : List (TriangleVertex V)} {x z : Fin 3} (hp : 2 ≤ p.length) (hn : p.Nodup)
    (hc : p.IsChain D) (hh : p.head? = some (.inl x)) (hl : p.getLast? = some (.inl z)) :
    (∃ v : Fin 3, p = [.inl v, .inl (successor v)] ∨ p = [.inl v, .inl (successor v), .inl (predecessor v)]) ∨
    (∃ v : Fin 3, ∃ q : List V, ∃ k : Fin 4, q ≠ [] ∧ p = demandWord v q k) ∨
    (∃ u v w : Fin 3, ∃ q r : List V, q ≠ [] ∧ r ≠ [] ∧ p = splitWord u v w q r) := by
  obtain ⟨m, rfl⟩ := outer_labels p x z hp hh hl
  have hsize := middle_label_length hn
  cases hlabels : triangleVertices m with
  | nil =>
    let q := coreVertices m
    have hq : m = q.map Sum.inr := eq_core_map_of_no_triangleVertices hlabels
    rw [hq] at hc hn ⊢
    by_cases he : q = []
    · rw [he] at hc ⊢
      have hxz : z = successor x := (htri x z).1 (List.isChain_cons_cons.1 hc).1
      exact Or.inl ⟨x, Or.inl (by simp [hxz])⟩
    · have hzx : z ≠ x := by
        have hnd := (nodup_iff_mixed_projections _).1 hn |>.1
        change (x :: triangleVertices (q.map Sum.inr ++ [Sum.inl z])).Nodup at hnd
        rw [triangleVertices_append, triangleVertices_right] at hnd
        change [x, z].Nodup at hnd
        simpa [eq_comm] using hnd
      rcases choose_other_label hzx with hz | hz
      · exact Or.inr (Or.inl ⟨x, q, 0, he, by simp [demandWord, hz]⟩)
      · exact Or.inr (Or.inl ⟨x, q, 1, he, by simp [demandWord, hz]⟩)
  | cons y t =>
    have ht : t = [] := by
      rw [hlabels, List.length_cons] at hsize
      exact List.length_eq_zero_iff.1 (by omega)
    subst t
    have hm : Sum.inl y ∈ m := mem_triangleVertices.1 (by simp [hlabels])
    obtain ⟨m₁, m₂, rfl⟩ := List.mem_iff_append.1 hm
    have ha : triangleVertices m₁ = [] ∧ triangleVertices m₂ = [] := by
      rw [triangleVertices_append] at hlabels
      change triangleVertices m₁ ++ y :: triangleVertices m₂ = [y] at hlabels
      have hlen := congrArg List.length hlabels
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
    let q := coreVertices m₁
    let r := coreVertices m₂
    have hq : m₁ = q.map Sum.inr := eq_core_map_of_no_triangleVertices ha.1
    have hr : m₂ = r.map Sum.inr := eq_core_map_of_no_triangleVertices ha.2
    rw [hq, hr] at hc hn ⊢
    have hdistinct : [x, y, z].Nodup := by
      have hnd := (nodup_iff_mixed_projections _).1 hn |>.1
      change (x :: triangleVertices ((q.map Sum.inr ++ Sum.inl y :: r.map Sum.inr) ++ [Sum.inl z])).Nodup at hnd
      have hf : triangleVertices (Sum.inl y :: r.map Sum.inr) = [y] := by
        change y :: triangleVertices (r.map Sum.inr) = [y]
        simp
      simp only [triangleVertices_append, triangleVertices_right, hf, List.nil_append] at hnd
      exact hnd
    by_cases hq' : q = []
    · have hxy : y = successor x := by
        rw [hq'] at hc
        exact (htri x y).1 (List.isChain_cons_cons.1 hc).1
      have hz := three_distinct_completion hdistinct hxy
      by_cases hr' : r = []
      · exact Or.inl ⟨x, Or.inr (by simp [hq', hr', hxy, hz])⟩
      · have hs : predecessor y = x := by
          subst y
          fin_cases x <;> decide
        have hz' : successor y = z := by
          rw [hxy, hz]
          exact successor_successor x
        exact Or.inr (Or.inl ⟨y, r, 2, hr', by simp [hq', demandWord, hs, hz']⟩)
    · by_cases hr' : r = []
      · have hchain : ([Sum.inl y, Sum.inl z] : List (TriangleVertex V)).IsChain D := by
          rw [hr'] at hc
          have hc' : ((Sum.inl x :: q.map Sum.inr) ++ [Sum.inl y, Sum.inl z]).IsChain D := by
            simpa [List.append_assoc] using hc
          exact hc'.right_of_append
        have hyz := (htri y z).1 (List.isChain_cons_cons.1 hchain).1
        have hrRot : [y, z, x].Nodup :=
          (List.nodup_rotate (l := [x, y, z]) (n := 1)).2 hdistinct
        have hx' := three_distinct_completion hrRot hyz
        have hxy' : successor x = y := by
          rw [hx', successor_predecessor]
        have hxz' : predecessor x = z := by rw [← successor_successor, hxy', hyz]
        exact Or.inr (Or.inl ⟨x, q, 3, hq', by simp [hr', demandWord, hxy', hxz', List.append_assoc]⟩)
      · exact Or.inr (Or.inr ⟨x, y, z, q, r, hq', hr', by simp [splitWord, List.append_assoc]⟩)

end

end ReidProof

/- CyclicSeparated -/
namespace ReidProof

section

variable {V : Type}

noncomputable def trianglePart (V : Type) : Finset (TriangleVertex V) := by
  classical
  exact Finset.univ.image Sum.inl

noncomputable def corePart (V : Type) [Fintype V] : Finset (TriangleVertex V) := by
  classical
  exact Finset.univ.image Sum.inr

theorem mem_trianglePart {u : TriangleVertex V} : u ∈ trianglePart V ↔ ∃ i : Fin 3, Sum.inl i = u := by
  classical
  simp [trianglePart]

theorem mem_corePart [Fintype V] {u : TriangleVertex V} : u ∈ corePart V ↔ ∃ x : V, Sum.inr x = u := by
  classical
  simp [corePart]

@[simp] theorem inl_mem_trianglePart (i : Fin 3) : Sum.inl i ∈ trianglePart V := by
  classical
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩

@[simp] theorem inr_mem_corePart [Fintype V] (x : V) : Sum.inr x ∈ corePart V := by
  classical
  exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩

def splitPrefix (x y : Fin 3) (q r : List V) : List (TriangleVertex V) :=
  [Sum.inl x] ++ q.map Sum.inr ++ [Sum.inl y] ++ r.map Sum.inr

theorem splitWord_eq_prefix (x y z : Fin 3) (q r : List V) :
    splitWord x y z q r = splitPrefix x y q r ++ [Sum.inl z] := rfl

theorem labels_splitPrefix (x y : Fin 3) (q r : List V) :
    triangleVertices (splitPrefix x y q r) = [x, y] := by
  simp only [splitPrefix, triangleVertices_append, triangleVertices_right, List.append_nil]
  rfl

noncomputable def separatedDemand [Fintype V] (D : TriangleVertex V → TriangleVertex V → Prop) :
    Finset (List (TriangleVertex V)) := by
  classical
  exact (positivePaths D Finset.univ (trianglePart V) (trianglePart V)).filter
    (fun p => ∃ x y z : Fin 3, ∃ q r : List V, q ≠ [] ∧ r ≠ [] ∧ p = splitWord x y z q r)

theorem separatedDemand_dropLast_inj [Fintype V] (D : TriangleVertex V → TriangleVertex V → Prop) :
    Set.InjOn List.dropLast (separatedDemand D : Set (List (TriangleVertex V))) := by
  classical
  intro p hp q hq heq
  obtain ⟨hp, x, y, z, p₁, p₂, _, _, rfl⟩ := Finset.mem_filter.1 hp
  obtain ⟨hq, x', y', z', q₁, q₂, _, _, rfl⟩ := Finset.mem_filter.1 hq
  obtain ⟨_, _, _, _, hnp, _⟩ := mem_positivePaths.1 hp
  obtain ⟨_, _, _, _, hnq, _⟩ := mem_positivePaths.1 hq
  have hpN := (nodup_iff_mixed_projections _).1 (mem_pathsIn.1 hnp).1.1 |>.1
  have hqN := (nodup_iff_mixed_projections _).1 (mem_pathsIn.1 hnq).1.1 |>.1
  simp only [splitWord_eq_prefix, triangleVertices_append, labels_splitPrefix] at hpN hqN
  change [x, y, z].Nodup at hpN
  change [x', y', z'].Nodup at hqN
  change (splitWord x y z p₁ p₂).dropLast = (splitWord x' y' z' q₁ q₂).dropLast at heq
  rw [splitWord_eq_prefix, splitWord_eq_prefix] at heq
  simp at heq
  have hl := congrArg triangleVertices heq
  simp only [labels_splitPrefix, List.cons.injEq] at hl
  obtain ⟨hx, hy, _⟩ := hl
  subst x' y'
  have hz : z = z' := (show ∀ x y z z' : Fin 3, [x, y, z].Nodup → [x, y, z'].Nodup → z = z' by decide)
    x y z z' hpN hqN
  rw [splitWord_eq_prefix, splitWord_eq_prefix, heq, hz]

theorem separatedDemand_dropLast_sub [Fintype V] [DecidableEq V]
    (D : TriangleVertex V → TriangleVertex V → Prop) :
    (separatedDemand D).image List.dropLast ⊆ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
  classical
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨hp, x, y, z, q, r, hqne, hrne, rfl⟩ := Finset.mem_filter.1 hp
  obtain ⟨_, _, _, _, hp, _⟩ := mem_positivePaths.1 hp
  obtain ⟨⟨hn, hc⟩, _, _, _⟩ := mem_pathsIn.1 hp
  have hrmap : r.map (Sum.inr : V → TriangleVertex V) ≠ [] := by simpa using hrne
  rw [splitWord_eq_prefix]
  simp only [List.dropLast_append_cons, List.dropLast_singleton, List.append_nil]
  have hnPre : (splitPrefix x y q r).Nodup := (List.nodup_append'.1 hn).1
  have hcPre : (splitPrefix x y q r).IsChain D := hc.left_of_append
  have hlen : 2 ≤ (splitPrefix x y q r).length := by
    simp only [splitPrefix, List.length_append, List.length_map, List.length_singleton]
    omega
  have hfirst : (splitPrefix x y q r).head? = some (.inl x) := rfl
  have hlast : (splitPrefix x y q r).getLast? = some (.inr (r.getLast hrne)) := by
    unfold splitPrefix
    rw [List.getLast?_append_of_ne_nil _ hrmap, List.getLast?_map, List.getLast?_eq_some_getLast hrne]
    rfl
  exact mem_positivePaths.2 ⟨.inl x, inl_mem_trianglePart _, .inr (r.getLast hrne), inr_mem_corePart _,
    mem_pathsIn.2 ⟨⟨hnPre, hcPre⟩, hfirst, hlast, by simp⟩, hlen⟩

end

end ReidProof

/- CorePathWords -/
namespace ReidProof

section

variable {V : Type}

def coreRelation (D : TriangleVertex V → TriangleVertex V → Prop) : V → V → Prop :=
  fun x y => D (.inr x) (.inr y)

noncomputable def corePaths [Fintype V] (D : TriangleVertex V → TriangleVertex V → Prop) :
    Finset (List V) := by
  classical
  exact (simpleLists V).filter (fun q => q ≠ [] ∧ q.IsChain (coreRelation D))

@[simp] theorem mem_corePaths [Fintype V] {D : TriangleVertex V → TriangleVertex V → Prop}
    {q : List V} : q ∈ corePaths D ↔ q.Nodup ∧ q ≠ [] ∧ q.IsChain (coreRelation D) := by
  classical
  simp [corePaths]

private theorem initialBlock_ne_nil (v k : Fin 3) : initialBlock v k ≠ [] := by
  fin_cases k <;> simp [initialBlock]

private theorem initialBlock_last (v k : Fin 3) :
    (initialBlock v k).getLast (initialBlock_ne_nil v k) = v := by
  fin_cases k <;> rfl

private theorem initialBlock_nodup (v k : Fin 3) : (initialBlock v k).Nodup := by
  fin_cases v <;> fin_cases k <;> decide

private theorem initialBlock_chain (v k : Fin 3) :
    (initialBlock v k).IsChain (fun i j => j = successor i) := by
  fin_cases v <;> fin_cases k <;> decide

theorem supplyWord_valid [Fintype V] {D : TriangleVertex V → TriangleVertex V → Prop}
    (htri : ∀ i j, D (.inl i) (.inl j) ↔ j = successor i) (v : Fin 3) {q : List V}
    (hq : q ∈ corePaths D) (h : ∀ x ∈ q.head?, D (.inl v) (.inr x)) (k : Fin 3) :
    supplyWord v q k ∈ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
  obtain ⟨hn, hne, hc⟩ := mem_corePaths.1 hq
  let p := initialBlock v k
  have hpn : p ≠ [] := initialBlock_ne_nil v k
  have hnp : (supplyWord v q k).Nodup := by
    rw [nodup_iff_mixed_projections, coreVertices_supplyWord]
    exact ⟨by simpa [supplyWord] using initialBlock_nodup v k, hn⟩
  have hpc : (p.map (Sum.inl : Fin 3 → TriangleVertex V)).IsChain D := (List.isChain_map _).2
    ((initialBlock_chain v k).imp (fun i j h => (htri i j).2 h))
  have hchain : (supplyWord v q k).IsChain D := by
    apply hpc.append ((List.isChain_map Sum.inr).2 hc)
    intro x hx y hy
    rw [List.getLast?_map, List.getLast?_eq_some_getLast hpn, initialBlock_last, Option.map_some] at hx
    have hxe : x = Sum.inl v := by simpa using hx.symm
    rw [List.head?_map, List.head?_eq_some_head hne, Option.map_some] at hy
    have hye : y = Sum.inr (q.head hne) := by simpa using hy.symm
    rw [hxe, hye]
    exact h _ (by simp [List.head?_eq_some_head hne])
  have hfirst : (supplyWord v q k).head? = some (.inl (p.head hpn)) := by
    unfold supplyWord
    rw [List.head?_append_of_ne_nil _ (by simpa using hpn), List.head?_map, List.head?_eq_some_head hpn]
    rfl
  have hlast : (supplyWord v q k).getLast? = some (.inr (q.getLast hne)) := by
    unfold supplyWord
    rw [List.getLast?_append_of_ne_nil _ (by simpa using hne), List.getLast?_map, List.getLast?_eq_some_getLast hne]
    rfl
  have hlen : 2 ≤ (supplyWord v q k).length := by
    have hpl := List.length_pos_iff.2 hpn
    have hql := List.length_pos_iff.2 hne
    change 2 ≤ (p.map Sum.inl ++ q.map (Sum.inr : V → TriangleVertex V)).length
    simp only [List.length_append, List.length_map]
    omega
  exact mem_positivePaths.2 ⟨_, inl_mem_trianglePart _, _, inr_mem_corePart _,
    mem_pathsIn.2 ⟨⟨hnp, hchain⟩, hfirst, hlast, by simp⟩, hlen⟩

private theorem middle_word_arcs {D : TriangleVertex V → TriangleVertex V → Prop}
    {q : List V} (hqn : q ≠ []) {left right : List (Fin 3)} (hL : left ≠ []) (hR : right ≠ [])
    (h : ((left.map Sum.inl ++ q.map Sum.inr) ++ right.map Sum.inl).IsChain D) :
     q.IsChain (coreRelation D) ∧
     D (.inl (left.getLast hL)) (.inr (q.head hqn)) ∧
     D (.inr (q.getLast hqn)) (.inl (right.head hR)) := by
  have hqn' : q.map (Sum.inr : V → TriangleVertex V) ≠ [] := by simpa using hqn
  have hLn : left.map (Sum.inl : Fin 3 → TriangleVertex V) ≠ [] := by simpa using hL
  have hRn : right.map (Sum.inl : Fin 3 → TriangleVertex V) ≠ [] := by simpa using hR
  have hMn : (left.map Sum.inl ++ q.map (Sum.inr : V → TriangleVertex V)) ≠ [] := by simp [hqn']
  refine ⟨(List.isChain_map Sum.inr).1 h.left_of_append.right_of_append, ?_, ?_⟩
  · simpa using h.left_of_append.rel_getLast_head_of_append hLn hqn'
  · simpa [List.getLast_append_of_ne_nil, hqn'] using h.rel_getLast_head_of_append hMn hRn

theorem demandWord_valid_imp {D : TriangleVertex V → TriangleVertex V → Prop}
    {q : List V} (hqn : q ≠ []) {v : Fin 3} {k : Fin 4} (h : (demandWord v q k).IsChain D) :
    q.IsChain (coreRelation D) ∧
    D (.inl v) (.inr (q.head hqn)) ∧ demandAllowed D v (q.getLast hqn) k := by
  fin_cases k
  · simpa [demandAllowed] using middle_word_arcs hqn (left := [v]) (right := [predecessor v])
      (by simp) (by simp) h
  · simpa [demandAllowed] using middle_word_arcs hqn (left := [v]) (right := [successor v])
      (by simp) (by simp) h
  · simpa [demandAllowed] using middle_word_arcs hqn (left := [predecessor v, v]) (right := [successor v])
      (by simp) (by simp) h
  · simpa [demandAllowed] using middle_word_arcs hqn (left := [v]) (right := [successor v, predecessor v])
      (by simp) (by simp) h

end

end ReidProof

/- CyclicAccounting -/
namespace ReidProof

section

variable {V : Type} [Fintype V]

noncomputable def firstLabels (D : TriangleVertex V → TriangleVertex V → Prop) (q : List V) :
    Finset (Fin 3) := by
  classical
  exact Finset.univ.filter (fun v => ∀ x ∈ q.head?, D (.inl v) (.inr x))

@[simp] theorem mem_firstLabels {D : TriangleVertex V → TriangleVertex V → Prop} {q : List V}
    {v : Fin 3} : v ∈ firstLabels D q ↔ ∀ x ∈ q.head?, D (.inl v) (.inr x) := by
  classical
  simp [firstLabels]

noncomputable def demandsAt (D : TriangleVertex V → TriangleVertex V → Prop)
    (q : List V) (v : Fin 3) : Finset (List (TriangleVertex V)) :=
  q.getLast?.elim ∅ (baselineDemand D v q)

private noncomputable def allBaselineDemand (D : TriangleVertex V → TriangleVertex V → Prop) :
    Finset (List (TriangleVertex V)) := by
  classical
  exact (corePaths D).biUnion (fun q => (firstLabels D q).biUnion (demandsAt D q))

noncomputable def allBaselineSupply (D : TriangleVertex V → TriangleVertex V → Prop) :
    Finset (List (TriangleVertex V)) := by
  classical
  exact (corePaths D).biUnion (fun q => (firstLabels D q).biUnion (fun v => baselineSupply v q))

private def triangleOnlyWord (p : Fin 3 × Fin 2) : List (TriangleVertex V) :=
  if p.2 = 0 then [.inl p.1, .inl (successor p.1)]
  else [.inl p.1, .inl (successor p.1), .inl (predecessor p.1)]

private noncomputable def triangleOnlyDemand (V : Type) : Finset (List (TriangleVertex V)) := by
  classical
  exact Finset.univ.image triangleOnlyWord

theorem cyclic_demand_upper (D : TriangleVertex V → TriangleVertex V → Prop)
    (htri : ∀ i j, D (.inl i) (.inl j) ↔ j = successor i) :
    (positivePaths D Finset.univ (trianglePart V) (trianglePart V)).card ≤
      6 + (separatedDemand D).card + ∑ q ∈ corePaths D, ∑ v ∈ firstLabels D q, (demandsAt D q v).card := by
  classical
  have hsub : positivePaths D Finset.univ (trianglePart V) (trianglePart V) ⊆
      triangleOnlyDemand V ∪ separatedDemand D ∪ allBaselineDemand D := by
    intro p hp
    obtain ⟨x, hx, y, hy, hpath, hlen⟩ := mem_positivePaths.1 hp
    obtain ⟨u, rfl⟩ := mem_trianglePart.1 hx
    obtain ⟨v, rfl⟩ := mem_trianglePart.1 hy
    obtain ⟨⟨hn, hc⟩, hh, hl, _⟩ := mem_pathsIn.1 hpath
    have hshape := triangle_input_shapes htri hlen hn hc hh hl
    rcases hshape with ⟨v, h | h⟩ | ⟨v, q, k, hqn, rfl⟩ | ⟨u, v, w, q, r, hq, hr, h⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨(v, 0), Finset.mem_univ _, h.symm⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨(v, 1), Finset.mem_univ _, h.symm⟩
    · apply Finset.mem_union_right
      obtain ⟨hqc, hfirst, hAllowed⟩ := demandWord_valid_imp hqn hc
      have hqN := (nodup_iff_mixed_projections _).1 hn |>.2
      rw [coreVertices_demandWord] at hqN
      refine Finset.mem_biUnion.2 ⟨q, mem_corePaths.2 ⟨hqN, hqn, hqc⟩,
        Finset.mem_biUnion.2 ⟨v, mem_firstLabels.2 ?_, ?_⟩⟩
      · intro x hx
        have he : q.head hqn = x := by simpa [List.head?_eq_some_head hqn] using hx
        exact he ▸ hfirst
      · unfold demandsAt
        rw [List.getLast?_eq_some_getLast hqn]
        exact Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hAllowed⟩, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, u, v, w, q, r, hq, hr, h⟩))
  have h₀ : (triangleOnlyDemand V).card ≤ 6 := Finset.card_image_le.trans (by simp)
  have hBase : (allBaselineDemand D).card ≤
      ∑ q ∈ corePaths D, ∑ v ∈ firstLabels D q, (demandsAt D q v).card := by
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
  calc
    _ ≤ (triangleOnlyDemand V ∪ separatedDemand D ∪ allBaselineDemand D).card := Finset.card_le_card hsub
    _ ≤ (triangleOnlyDemand V ∪ separatedDemand D).card + (allBaselineDemand D).card := Finset.card_union_le _ _
    _ ≤ (triangleOnlyDemand V).card + (separatedDemand D).card + (allBaselineDemand D).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := by omega

theorem baseline_supply_sub (D : TriangleVertex V → TriangleVertex V → Prop)
    (htri : ∀ i j, D (.inl i) (.inl j) ↔ j = successor i) :
    allBaselineSupply D ⊆ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
  classical
  intro p hp
  obtain ⟨q, hq, hqSupply⟩ := Finset.mem_biUnion.1 hp
  obtain ⟨v, hv, hsup⟩ := Finset.mem_biUnion.1 hqSupply
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hsup
  exact supplyWord_valid htri v hq (mem_firstLabels.1 hv) k

theorem baseline_supply_card (D : TriangleVertex V → TriangleVertex V → Prop) :
    (allBaselineSupply D).card = ∑ q ∈ corePaths D, ∑ _ ∈ firstLabels D q, 3 := by
  classical
  have hq : (corePaths D : Set (List V)).PairwiseDisjoint
      (fun q => (firstLabels D q).biUnion (fun v => baselineSupply v q)) := by
    intro q _ r _ hne
    change Disjoint ((firstLabels D q).biUnion (fun v => baselineSupply v q))
      ((firstLabels D r).biUnion (fun v => baselineSupply v r))
    rw [Finset.disjoint_left]
    intro p hp hr
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.1 hr
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hw
    exact hne (supplyWord_key_injective (hk.trans hj.symm)).2.1
  have hv (q : List V) : (firstLabels D q : Set (Fin 3)).PairwiseDisjoint
      (fun v => baselineSupply v q) := by
    intro v _ w _ hne
    change Disjoint (baselineSupply v q) (baselineSupply w q)
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hq
    exact hne (supplyWord_key_injective (hk.trans hj.symm)).1
  unfold allBaselineSupply
  rw [Finset.card_biUnion hq]
  exact Finset.sum_congr rfl fun q _ => by rw [Finset.card_biUnion (hv q)]; simp

end

end ReidProof

/- MapPaths -/
namespace ReidProof

private theorem list_lift_of_mem_map {U W : Type} (f : U ↪ W) (S : Finset U) {q : List W}
    (h : ∀ v ∈ q, v ∈ S.map f) : ∃ p : List U, p.map f = q ∧ ∀ v ∈ p, v ∈ S := by
  induction q with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons y q ih =>
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (h y List.mem_cons_self)
    obtain ⟨p, rfl, hp⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨x :: p, rfl, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hp _ hy

theorem map_positivePaths {U W : Type} [Fintype U] [Fintype W] [DecidableEq W] (f : U ↪ W) (D : W → W → Prop)
    (S I J : Finset U) :
    (positivePaths (fun x y => D (f x) (f y)) S I J).image (List.map f) =
      positivePaths D (S.map f) (I.map f) (J.map f) := by
  classical
  ext q
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, hx, y, hy, hp, hlen⟩ := mem_positivePaths.1 hp
    obtain ⟨⟨hn, hc⟩, hh, hl, hs⟩ := mem_pathsIn.1 hp
    refine mem_positivePaths.2 ⟨f x, Finset.mem_map.2 ⟨x, hx, rfl⟩, f y, Finset.mem_map.2 ⟨y, hy, rfl⟩,
      mem_pathsIn.2 ⟨⟨hn.map f.injective, (List.isChain_map f).2 hc⟩, by simp [hh], by simp [hl], ?_⟩,
      by simpa using hlen⟩
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    exact Finset.mem_map.2 ⟨w, hs w hw, rfl⟩
  · intro hq
    obtain ⟨x', hx', y', hy', hq, hl'⟩ := mem_positivePaths.1 hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hy'
    obtain ⟨⟨hn, hc⟩, hh, hl, hs⟩ := mem_pathsIn.1 hq
    obtain ⟨p, rfl, hp⟩ := list_lift_of_mem_map f S hs
    refine ⟨p, mem_positivePaths.2 ⟨x, hx, y, hy, mem_pathsIn.2
      ⟨⟨hn.of_map, (List.isChain_map f).1 hc⟩, ?_, ?_, hp⟩, by simpa using hl'⟩, rfl⟩
    · apply Option.map_injective f.injective
      simpa only [List.head?_map, Option.map_some] using hh
    · apply Option.map_injective f.injective
      simpa only [List.getLast?_map, Option.map_some] using hl

theorem card_map_positivePaths {U W : Type} [Fintype U] [Fintype W] [DecidableEq W]
    (f : U ↪ W) (D : W → W → Prop)
    (S I J : Finset U) :
    (positivePaths D (S.map f) (I.map f) (J.map f)).card =
      (positivePaths (fun x y => D (f x) (f y)) S I J).card := by
  classical
  rw [← map_positivePaths, Finset.card_image_of_injective _ (List.map_injective_iff.2 f.injective)]

end ReidProof

/- Reduction -/
namespace ReidProof

open OMA.S_reid_conjecture_adam_three_arc_connected_tournaments

def Improves {n : ℕ} (D : RelationOn n) : Prop :=
  ∃ a b, D a b ∧ (cycles (reverse D a b)).ncard < (cycles D).ncard

theorem improves_transpose {n : ℕ} {D : RelationOn n} (h : Improves (transpose D)) : Improves D := by
  obtain ⟨a, b, hab, hlt⟩ := h
  refine ⟨b, a, hab, ?_⟩
  rw [← transpose_reverse]
  simpa only [cycleCount_transpose] using hlt

theorem reid_of_cut_cases
    (nonSingleton : ∀ {n : ℕ} {D : RelationOn n}, IsTournament D → IsArcConnected D 3 →
      ∀ {L : Finset (Fin n)}, (cut D L).card = 3 → 2 ≤ L.card → 2 ≤ Lᶜ.card → Improves D)
    (cyclic : ∀ {n : ℕ} {D : RelationOn n}, IsTournament D →
      (∀ v, 3 ≤ (outNeighbors D v).card) → ∀ {a x y z : Fin n},
      x ≠ y → x ≠ z → y ≠ z → outNeighbors D a = {x, y, z} →
      D x y → D y z → D z x → Improves D)
    {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    (h3 : IsArcConnected D 3) (h4 : ¬ IsArcConnected D 4) : Improves D := by
  classical
  obtain ⟨L, ⟨x, hx⟩, ⟨y, hy⟩, hc⟩ := exists_three_cut h3 h4
  have hxy : x ≠ y := fun he => hy (he ▸ hx)
  have another (v : Fin n) : ∃ w, v ≠ w := by
    by_cases he : v = x
    · exact ⟨y, by simpa only [he] using hxy⟩
    · exact ⟨x, he⟩
  have singleton {E : RelationOn n} (hE : IsTournament E)
      (hmin : ∀ v, 3 ≤ (outNeighbors E v).card)
      {a : Fin n} (ha : (outNeighbors E a).card = 3) : Improves E := by
    rcases outdegree_three_split hE ha hmin with ⟨b, hb, hlt⟩ | ⟨u, v, w, huv, huw, hvw, he, h₁, h₂, h₃⟩
    · exact ⟨a, b, hb, hlt⟩
    · exact cyclic hE hmin huv huw hvw he h₁ h₂ h₃
  by_cases hleft : 2 ≤ L.card
  · by_cases hright : 2 ≤ Lᶜ.card
    · exact nonSingleton hD h3 hc hleft hright
    · have hpos : 0 < Lᶜ.card := Finset.card_pos.2 ⟨y, Finset.mem_compl.2 hy⟩
      obtain ⟨a, he⟩ := Finset.card_eq_one.1 (show Lᶜ.card = 1 by omega)
      have ha : (outNeighbors (transpose D) a).card = 3 := by
        rw [outNeighbors_eq_cut (transpose_tournament hD), ← he, card_transpose_cut, hc]
      apply improves_transpose (singleton (transpose_tournament hD) ?_ ha)
      intro v
      obtain ⟨w, hw⟩ := another v
      have ht := card_transpose_cut D ({v}ᶜ)
      simp only [compl_compl] at ht
      rw [outNeighbors_eq_cut (transpose_tournament hD), ht]
      exact cut_lower h3 (show w ∈ ({v}ᶜ : Finset (Fin n)) by simpa using hw.symm)
        (show v ∉ ({v}ᶜ : Finset (Fin n)) by simp)
  · have hpos : 0 < L.card := Finset.card_pos.2 ⟨x, hx⟩
    obtain ⟨a, he⟩ := Finset.card_eq_one.1 (show L.card = 1 by omega)
    have ha : (outNeighbors D a).card = 3 := by rw [outNeighbors_eq_cut hD, ← he, hc]
    apply singleton hD ?_ ha
    intro v
    obtain ⟨w, hw⟩ := another v
    rw [outNeighbors_eq_cut hD]
    exact cut_outdegree_lower h3 hw

end ReidProof

/- TriangleReduction -/
namespace ReidProof

open OMA.S_reid_conjecture_adam_three_arc_connected_tournaments

noncomputable def coreNeighbors {V : Type} [Fintype V] (E : TriangleVertex V → TriangleVertex V → Prop)
    (i : Fin 3) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => E (.inl i) (.inr x))

def CyclicPathComparison : Prop :=
  ∀ (V : Type) [Fintype V] (E : TriangleVertex V → TriangleVertex V → Prop),
    (∀ x, ¬ E x x) → (∀ x y, x ≠ y → (E x y ↔ ¬ E y x)) →
    (∀ i j, E (.inl i) (.inl j) ↔ j = successor i) →
    (∀ i, 2 ≤ (coreNeighbors E i).card) →
    (positivePaths E Finset.univ (trianglePart V) (trianglePart V)).card <
      (positivePaths E Finset.univ (trianglePart V) (corePart V)).card

private def triangleLabel {n : ℕ} (x y z : Fin n) (i : Fin 3) : Fin n :=
  match i.val with
  | 0 => x
  | 1 => y
  | _ => z

theorem cyclic_singleton_of_comparison (hComparison : CyclicPathComparison)
    {n : ℕ} {D : RelationOn n} (hD : IsTournament D) (hmin : ∀ v, 3 ≤ (outNeighbors D v).card)
    {a x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hset : outNeighbors D a = {x, y, z}) (h₀ : D x y) (h₁ : D y z) (h₂ : D z x) : Improves D := by
  classical
  let V := ↥(incoming D a)
  let label := triangleLabel x y z
  have hlabel : Function.Injective label := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [label, triangleLabel, eq_comm]
  have hB (i : Fin 3) : D a (label i) := by
    apply mem_outNeighbors.1
    fin_cases i <;> simp [hset, label, triangleLabel]
  have hdisjoint (i : Fin 3) (s : V) : label i ≠ s := by
    intro he
    have hai : D a s := he ▸ hB i
    have hsa : D (s : Fin n) a := mem_incoming.1 s.2
    have hne : a ≠ (s : Fin n) := fun h => hD.1 s (h ▸ hai)
    exact ((hD.2 a s hne).1 hai) hsa
  let f : TriangleVertex V ↪ Fin n := ⟨Sum.elim label Subtype.val, by
    rintro (i | v) (j | w) he
    · exact congrArg Sum.inl (hlabel he)
    · exact (hdisjoint i w he).elim
    · exact (hdisjoint j v he.symm).elim
    · exact congrArg Sum.inr (Subtype.ext he)⟩
  let E : TriangleVertex V → TriangleVertex V → Prop := fun u v => D (f u) (f v)
  have hpartB : (trianglePart V).map f = outNeighbors D a := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
      obtain ⟨i, rfl⟩ := mem_trianglePart.1 hu
      exact mem_outNeighbors.2 (hB i)
    · intro hv
      rw [hset] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_map.2 ⟨Sum.inl 0, inl_mem_trianglePart _, rfl⟩
      · exact Finset.mem_map.2 ⟨Sum.inl 1, inl_mem_trianglePart _, rfl⟩
      · exact Finset.mem_map.2 ⟨Sum.inl 2, inl_mem_trianglePart _, rfl⟩
  have hpartC : (corePart V).map f = incoming D a := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
      obtain ⟨w, rfl⟩ := mem_corePart.1 hu
      exact w.2
    · intro hv
      exact Finset.mem_map.2 ⟨Sum.inr ⟨v, hv⟩, inr_mem_corePart _, rfl⟩
  have hall : (Finset.univ.map f) = Finset.univ.erase a := by
    ext v
    constructor
    · intro hv
      obtain ⟨(i | s), _, rfl⟩ := Finset.mem_map.1 hv
      · exact Finset.mem_erase.2 ⟨fun h => hD.1 a (h ▸ hB i), Finset.mem_univ _⟩
      · have hsa : D (s : Fin n) a := mem_incoming.1 s.2
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
        change (s : Fin n) ≠ a
        intro h
        rw [h] at hsa
        exact hD.1 a hsa
    · intro hv
      have hva := (Finset.mem_erase.1 hv).1
      by_cases ha : D a v
      · have hv' := mem_outNeighbors.2 ha
        rw [← hpartB] at hv'
        exact Finset.map_subset_map.2 (Finset.subset_univ _) hv'
      · have hv' := mem_incoming.2 ((hD.2 v a hva).2 ha)
        rw [← hpartC] at hv'
        exact Finset.map_subset_map.2 (Finset.subset_univ _) hv'
  have htri (i j : Fin 3) : E (.inl i) (.inl j) ↔ j = successor i := by
    have h₀' := (hD.2 x y hxy).1 h₀
    have h₁' := (hD.2 y z hyz).1 h₁
    have h₂' := (hD.2 z x hxz.symm).1 h₂
    have hn (u : Fin n) := hD.1 u
    have hs₀ : successor 0 = 1 := rfl
    have hs₁ : successor 1 = 2 := rfl
    have hs₂ : successor 2 = 0 := rfl
    change D (label i) (label j) ↔ j = successor i
    fin_cases i <;> fin_cases j <;>
      simp [label, triangleLabel, hs₀, hs₁, hs₂, h₀, h₁, h₂, h₀', h₁', h₂', hn]
  have hdeg (i : Fin 3) : 2 ≤ (coreNeighbors E i).card := by
    let F := fun s : V => (s : Fin n)
    let emb : V ↪ Fin n := ⟨F, fun _ _ h => Subtype.ext h⟩
    have hsub : outNeighbors D (label i) ⊆ insert (label (successor i)) ((coreNeighbors E i).map emb) := by
      intro v hv
      have hd : D (label i) v := mem_outNeighbors.1 hv
      have hvne : v ≠ a := fun h => ((hD.2 a (label i) (fun he => hD.1 a (he.symm ▸ hB i))).1 (hB i)) (h ▸ hd)
      have hvOut : v ∈ Finset.univ.map f := hall.symm ▸ Finset.mem_erase.2 ⟨hvne, Finset.mem_univ _⟩
      obtain ⟨(j | u), _, rfl⟩ := Finset.mem_map.1 hvOut
      · exact Finset.mem_insert.2 (Or.inl (congrArg label ((htri i j).1 hd)))
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_map.2 ⟨u,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, rfl⟩))
    have hle := Finset.card_le_card hsub
    have hadd := Finset.card_insert_le (a := label (successor i)) (s := (coreNeighbors E i).map emb)
    rw [Finset.card_map] at hadd
    have hlo := hmin (label i)
    omega
  have hE := hComparison V E (fun u => hD.1 (f u))
    (fun u v h => hD.2 (f u) (f v) (fun he => h (f.injective he))) htri hdeg
  have hleft := card_map_positivePaths f D Finset.univ (trianglePart V) (trianglePart V)
  have hright := card_map_positivePaths f D Finset.univ (trianglePart V) (corePart V)
  rw [hall, hpartB] at hleft hright
  rw [hpartC] at hright
  obtain ⟨b, hb, hlt⟩ := singleton_improves_of_total_paths hD a (by rw [hleft, hright]; exact hE)
  exact ⟨a, b, hb, hlt⟩

end ReidProof

/- ValidInsertions -/
namespace ReidProof

section

variable {V : Type}

theorem initial_typeOne (v : Fin 3) {p : List V} (hn : p ≠ []) (q : List V) :
    initialTriangleVertices (typeOne v p q) = [predecessor v, v] := by
  simpa only [typeOne, List.append_assoc, List.map_cons, List.map_nil] using initialTriangleVertices_block [predecessor v, v] p
    ([Sum.inl (successor v)] ++ q.map Sum.inr) hn

theorem initial_typeTwo (v : Fin 3) {p : List V} (hn : p ≠ []) (q : List V) :
    initialTriangleVertices (typeTwo v p q) = [v] := by
  simpa only [typeTwo, List.append_assoc, List.map_cons, List.map_nil] using initialTriangleVertices_block [v] p
    ([Sum.inl (successor v), Sum.inl (predecessor v)] ++ q.map Sum.inr) hn

theorem initial_splitPrefix (x y : Fin 3) {p : List V} (hn : p ≠ []) (q : List V) :
    initialTriangleVertices (splitPrefix x y p q) = [x] := by
  simpa only [splitPrefix, List.append_assoc, List.map_cons, List.map_nil] using initialTriangleVertices_block [x] p
    ([Sum.inl y] ++ q.map Sum.inr) hn

theorem typeOne_output [Fintype V] {D : TriangleVertex V → TriangleVertex V → Prop}
    (htri : ∀ v, D (.inl v) (.inl (successor v))) (v : Fin 3) {p q : List V}
    (hpn : p ≠ []) (hqn : q ≠ []) (hn : (p ++ q).Nodup)
    (hp : p.IsChain (coreRelation D)) (hq : q.IsChain (coreRelation D))
    (h₁ : D (.inl v) (.inr (p.head hpn))) (h₂ : D (.inr (p.getLast hpn)) (.inl (successor v)))
    (h₃ : D (.inl (successor v)) (.inr (q.head hqn))) :
    typeOne v p q ∈ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
  refine mem_positivePaths.2 ⟨.inl (predecessor v), inl_mem_trianglePart _, .inr (q.getLast hqn), inr_mem_corePart _,
    mem_pathsIn.2 ⟨⟨typeOne_nodup v hn, typeOne_chain htri v hpn hqn hp hq h₁ h₂ h₃⟩,
      ?_, ?_, by simp⟩, ?_⟩
  · exact (show (typeOne v p q).head? = some (.inl (predecessor v)) from rfl)
  · unfold typeOne
    rw [List.getLast?_append_of_ne_nil _ (by simpa using hqn), List.getLast?_map,
      List.getLast?_eq_some_getLast hqn]
    rfl
  · unfold typeOne
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega

theorem typeTwo_output [Fintype V] {D : TriangleVertex V → TriangleVertex V → Prop}
    (htri : ∀ v, D (.inl v) (.inl (successor v))) (v : Fin 3) {p q : List V}
    (hpn : p ≠ []) (hqn : q ≠ []) (hn : (p ++ q).Nodup)
    (hp : p.IsChain (coreRelation D)) (hq : q.IsChain (coreRelation D))
    (h₁ : D (.inl v) (.inr (p.head hpn))) (h₂ : D (.inr (p.getLast hpn)) (.inl (successor v)))
    (h₃ : D (.inl (predecessor v)) (.inr (q.head hqn))) :
    typeTwo v p q ∈ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
  refine mem_positivePaths.2 ⟨.inl v, inl_mem_trianglePart _, .inr (q.getLast hqn), inr_mem_corePart _,
    mem_pathsIn.2 ⟨⟨typeTwo_nodup v hn, typeTwo_chain htri v hpn hqn hp hq h₁ h₂ h₃⟩,
      ?_, ?_, by simp⟩, ?_⟩
  · exact (show (typeTwo v p q).head? = some (.inl v) from rfl)
  · unfold typeTwo
    rw [List.getLast?_append_of_ne_nil _ (by simpa using hqn), List.getLast?_map,
      List.getLast?_eq_some_getLast hqn]
    rfl
  · unfold typeTwo
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega

end

end ReidProof

/- Reservations -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def outsideCore (D : TriangleVertex V → TriangleVertex V → Prop)
    (q : List V) (v : Fin 3) : Finset V :=
  coreNeighbors D v \ q.toFinset

noncomputable def insideCore (D : TriangleVertex V → TriangleVertex V → Prop)
    (q : List V) (v : Fin 3) : Finset V :=
  coreNeighbors D v ∩ q.toFinset

def hasDeficit (D : TriangleVertex V → TriangleVertex V → Prop) (q : List V) (v : Fin 3) : Prop :=
  ∀ z ∈ q.getLast?, D (.inr z) (.inl (predecessor v)) ∧ D (.inr z) (.inl (successor v))

noncomputable def extension (D : TriangleVertex V → TriangleVertex V → Prop) (q : List V)
    (v : Fin 3) : Option (List (TriangleVertex V)) := by
  classical
  exact if h : (outsideCore D q (predecessor v)).Nonempty then
    some (typeTwo v q [h.choose])
  else if (insideCore D q (successor v)).card ≤ 1 then
    if h : (outsideCore D q (successor v)).Nonempty then some (typeOne v q [h.choose]) else none
  else none

theorem extension_shape {D : TriangleVertex V → TriangleVertex V → Prop} {q : List V} {v : Fin 3}
    {p : List (TriangleVertex V)} (h : extension D q v = some p) :
    (∃ x ∈ outsideCore D q (predecessor v), p = typeTwo v q [x]) ∨
      (outsideCore D q (predecessor v) = ∅ ∧ (insideCore D q (successor v)).card ≤ 1 ∧
        ∃ x ∈ outsideCore D q (successor v), p = typeOne v q [x]) := by
  classical
  unfold extension at h
  split at h
  · rename_i hOut
    exact Or.inl ⟨hOut.choose, hOut.choose_spec, (Option.some.inj h).symm⟩
  · rename_i hOut
    split at h
    · rename_i hSmall
      split at h
      · rename_i hIn
        exact Or.inr ⟨Finset.not_nonempty_iff_eq_empty.1 hOut, hSmall,
          hIn.choose, hIn.choose_spec, (Option.some.inj h).symm⟩
      · simp at h
    · simp at h

private theorem outsideCore_nonempty_of_inside_small {D : TriangleVertex V → TriangleVertex V → Prop}
    (q : List V) {v : Fin 3} (hdeg : 2 ≤ (coreNeighbors D v).card) (h : (insideCore D q v).card ≤ 1) :
    (outsideCore D q v).Nonempty := by
  by_contra hn
  have he : coreNeighbors D v ⊆ q.toFinset := Finset.sdiff_eq_empty_iff_subset.1
    (Finset.not_nonempty_iff_eq_empty.1 hn)
  have hi : insideCore D q v = coreNeighbors D v := Finset.inter_eq_left.2 he
  rw [hi] at h
  omega

theorem extension_none_large {D : TriangleVertex V → TriangleVertex V → Prop} {q : List V} {v : Fin 3}
    (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card) (h : extension D q v = none) :
    outsideCore D q (predecessor v) = ∅ ∧
      2 ≤ (insideCore D q (predecessor v)).card ∧ 2 ≤ (insideCore D q (successor v)).card := by
  classical
  have hn : ¬ (outsideCore D q (predecessor v)).Nonempty := by
    intro he
    simp [extension, he] at h
  have hOut := Finset.not_nonempty_iff_eq_empty.1 hn
  have hs : coreNeighbors D (predecessor v) ⊆ q.toFinset := Finset.sdiff_eq_empty_iff_subset.1 hOut
  have hIn : insideCore D q (predecessor v) = coreNeighbors D (predecessor v) := Finset.inter_eq_left.2 hs
  refine ⟨hOut, by rw [hIn]; exact hdeg _, ?_⟩
  by_contra! he
  have hSmall : (insideCore D q (successor v)).card ≤ 1 := by omega
  have hout := outsideCore_nonempty_of_inside_small q (hdeg (successor v)) hSmall
  simp [extension, hn, hSmall, hout] at h

theorem extension_inj {D : TriangleVertex V → TriangleVertex V → Prop} {q r : List V}
    {v w : Fin 3} {p : List (TriangleVertex V)} (hqn : q ≠ []) (hrn : r ≠ [])
    (hq : extension D q v = some p) (hr : extension D r w = some p) : v = w ∧ q = r := by
  rcases extension_shape hq with ⟨d, _, he⟩ | ⟨_, _, d, _, he⟩ <;>
    rcases extension_shape hr with ⟨d', _, he'⟩ | ⟨_, _, d', _, he'⟩
  · obtain ⟨hvw, hqr, _⟩ := typeTwo_injective (he.symm.trans he')
    exact ⟨hvw, hqr⟩
  · exact (typeOne_ne_typeTwo w v r [d'] q [d] hqn (he'.symm.trans he)).elim
  · exact (typeOne_ne_typeTwo v w q [d] r [d'] hrn (he.symm.trans he')).elim
  · obtain ⟨hvw, hqr, _⟩ := typeOne_injective (he.symm.trans he')
    exact ⟨hvw, hqr⟩

theorem extension_output {D : TriangleVertex V → TriangleVertex V → Prop}
    (hTri : ∀ v, D (.inl v) (.inl (successor v))) {q : List V} {v : Fin 3} {p : List (TriangleVertex V)}
    (hq : q ∈ corePaths D) (hv : v ∈ firstLabels D q) (hd : hasDeficit D q v)
    (he : extension D q v = some p) : p ∈ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
  classical
  obtain ⟨hn, hqn, hc⟩ := mem_corePaths.1 hq
  have hstart := (mem_firstLabels.1 hv) (q.head hqn) (by simp [List.head?_eq_some_head hqn])
  have hend := (hd (q.getLast hqn) (by simp [List.getLast?_eq_some_getLast hqn])).2
  rcases extension_shape he with ⟨d, hOut, rfl⟩ | ⟨_, _, d, hOut, rfl⟩
  · obtain ⟨hdOut, hdq⟩ := Finset.mem_sdiff.1 hOut
    have hnd : (q ++ [d]).Nodup := hn.append (by simp) (by simpa [List.disjoint_left] using hdq)
    exact typeTwo_output hTri v hqn (by simp) hnd hc (List.IsChain.singleton d) hstart hend
      (Finset.mem_filter.1 hdOut).2
  · obtain ⟨hdOut, hdq⟩ := Finset.mem_sdiff.1 hOut
    have hnd : (q ++ [d]).Nodup := hn.append (by simp) (by simpa [List.disjoint_left] using hdq)
    exact typeOne_output hTri v hqn (by simp) hnd hc (List.IsChain.singleton d) hstart hend
      (Finset.mem_filter.1 hdOut).2

end

end ReidProof

/- FreeExtensions -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def deficitKeys (D : TriangleVertex V → TriangleVertex V → Prop) :
    Finset (Σ _ : List V, Fin 3) := by
  classical
  exact ((corePaths D).sigma (firstLabels D)).filter (fun key => hasDeficit D key.1 key.2)

noncomputable def paidKeys (D : TriangleVertex V → TriangleVertex V → Prop) : Finset (Σ _ : List V, Fin 3) :=
  (deficitKeys D).filter (fun key => (extension D key.1 key.2).isSome)

noncomputable def reservedOutputs (D : TriangleVertex V → TriangleVertex V → Prop) :
    Finset (List (TriangleVertex V)) :=
  (deficitKeys D).biUnion (fun key => (extension D key.1 key.2).toFinset)

omit [DecidableEq V] in
@[simp] theorem mem_deficitKeys {D : TriangleVertex V → TriangleVertex V → Prop}
    {q : List V} {v : Fin 3} : Sigma.mk q v ∈ deficitKeys D ↔
      q ∈ corePaths D ∧ v ∈ firstLabels D q ∧ hasDeficit D q v := by
  classical
  simp only [deficitKeys, Finset.mem_filter, Finset.mem_sigma, and_assoc]

theorem mem_reservedOutputs {D : TriangleVertex V → TriangleVertex V → Prop} {p : List (TriangleVertex V)} :
    p ∈ reservedOutputs D ↔ ∃ q ∈ corePaths D, ∃ v ∈ firstLabels D q,
      hasDeficit D q v ∧ extension D q v = some p := by
  classical
  constructor
  · intro h
    obtain ⟨⟨q, v⟩, hk, hp⟩ := Finset.mem_biUnion.1 h
    obtain ⟨hq, hv, hd⟩ := mem_deficitKeys.1 hk
    exact ⟨q, hq, v, hv, hd, by simpa [Option.mem_def] using hp⟩
  · rintro ⟨q, hq, v, hv, hd, he⟩
    exact Finset.mem_biUnion.2 ⟨⟨q, v⟩, mem_deficitKeys.2 ⟨hq, hv, hd⟩, by simp [he]⟩

theorem reservedOutputs_sub {D : TriangleVertex V → TriangleVertex V → Prop}
    (hTri : ∀ v, D (.inl v) (.inl (successor v))) :
    reservedOutputs D ⊆ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
  intro p hp
  obtain ⟨q, hq, v, hv, hd, he⟩ := mem_reservedOutputs.1 hp
  exact extension_output hTri hq hv hd he

theorem reservedOutputs_card (D : TriangleVertex V → TriangleVertex V → Prop) :
    (reservedOutputs D).card = (paidKeys D).card := by
  classical
  have hd : (deficitKeys D : Set (Σ _ : List V, Fin 3)).PairwiseDisjoint
      (fun key => (extension D key.1 key.2).toFinset) := by
    rintro ⟨q, v⟩ hq ⟨r, w⟩ hr hne
    change Disjoint (extension D q v).toFinset (extension D r w).toFinset
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h₁ : extension D q v = some p := by simpa [Option.mem_def] using hp
    have h₂ : extension D r w = some p := by simpa [Option.mem_def] using hp'
    have hqn := (mem_corePaths.1 (mem_deficitKeys.1 hq).1).2.1
    have hrn := (mem_corePaths.1 (mem_deficitKeys.1 hr).1).2.1
    obtain ⟨rfl, rfl⟩ := extension_inj hqn hrn h₁ h₂
    exact hne rfl
  unfold reservedOutputs paidKeys
  rw [Finset.card_biUnion hd]
  have hc : ((deficitKeys D).filter (fun key => (extension D key.1 key.2).isSome)).card =
      ∑ key ∈ deficitKeys D, if (extension D key.1 key.2).isSome then (1 : ℕ) else 0 :=
    Finset.natCast_card_filter (R := ℕ) _ _
  rw [hc]
  exact Finset.sum_congr rfl (fun key _ => by cases extension D key.1 key.2 <;> simp)

theorem reserved_typeOne_cases {D : TriangleVertex V → TriangleVertex V → Prop}
    {v : Fin 3} {l r : List V} (h : typeOne v l r ∈ reservedOutputs D) :
    ∃ d ∈ outsideCore D l (successor v), r = [d] ∧ outsideCore D l (predecessor v) = ∅ := by
  obtain ⟨q, hq, w, _, _, he⟩ := mem_reservedOutputs.1 h
  rcases extension_shape he with ⟨d, _, hEq⟩ | ⟨hOut, _, d, hd, hEq⟩
  · exact (typeOne_ne_typeTwo v w l r q [d] (mem_corePaths.1 hq).2.1 hEq).elim
  · obtain ⟨rfl, rfl, hr⟩ := typeOne_injective hEq
    exact ⟨d, hd, hr, hOut⟩

theorem reserved_typeTwo_cases {D : TriangleVertex V → TriangleVertex V → Prop}
    {v : Fin 3} {l r : List V} (hln : l ≠ []) (h : typeTwo v l r ∈ reservedOutputs D) :
    ∃ d ∈ outsideCore D l (predecessor v), r = [d] := by
  obtain ⟨q, _, w, _, _, he⟩ := mem_reservedOutputs.1 h
  rcases extension_shape he with ⟨d, hd, hEq⟩ | ⟨_, _, d, _, hEq⟩
  · obtain ⟨rfl, rfl, hr⟩ := typeTwo_injective hEq
    exact ⟨d, hd, hr⟩
  · exact (typeOne_ne_typeTwo w v q [d] l r hln hEq.symm).elim

end

end ReidProof

/- CyclicCounts -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

def entries (σ : Equiv.Perm V) (S : Finset V) : Finset V :=
  S.filter (fun x => σ.symm x ∉ S)

def follows (σ : Equiv.Perm V) (S T : Finset V) : Finset V :=
  T.filter (fun x => σ.symm x ∈ S)

omit [Fintype V] [DecidableEq V] in
private theorem subset_of_prev_closed (σ : Equiv.Perm V) {U S : Finset V}
    (hσ : ∀ x ∈ U, ∀ y ∈ U, ∃ k : ℕ, (σ.symm^[k]) x = y) (hsub : S ⊆ U)
    (hS : S.Nonempty) (hclosed : ∀ v ∈ S, σ.symm v ∈ S) : U ⊆ S := by
  obtain ⟨x, hx⟩ := hS
  have hpow (k : ℕ) : (σ.symm^[k]) x ∈ S := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
  intro y hy
  obtain ⟨k, rfl⟩ := hσ x (hsub hx) y hy
  exact hpow k

omit [Fintype V] in
theorem entries_nonempty (σ : Equiv.Perm V) {U S : Finset V}
    (hσ : ∀ x ∈ U, ∀ y ∈ U, ∃ k : ℕ, (σ.symm^[k]) x = y) (hsub : S ⊆ U)
    (hS : S.Nonempty) (hproper : S ≠ U) : (entries σ S).Nonempty := by
  by_contra h
  apply hproper (Finset.Subset.antisymm hsub (subset_of_prev_closed σ hσ hsub hS ?_))
  intro x hx
  by_contra hn
  exact h ⟨x, Finset.mem_filter.2 ⟨hx, hn⟩⟩

omit [Fintype V] in
theorem entry_followed_inside (σ : Equiv.Perm V) {U S : Finset V} {x : V}
    (hσ : ∀ x ∈ U, ∀ y ∈ U, ∃ k : ℕ, (σ.symm^[k]) x = y) (hsub : S ⊆ U)
    (hS : 2 ≤ S.card) (he : entries σ S = {x}) : σ x ∈ S := by
  have hx : x ∈ entries σ S := by simp [he]
  have hxS := (Finset.mem_filter.1 hx).1
  by_contra hn
  have hpositive : (S.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hxS]
    omega
  have hfull := subset_of_prev_closed σ hσ ((Finset.erase_subset _ _).trans hsub) hpositive (by
    intro y hy
    obtain ⟨hyx, hyS⟩ := Finset.mem_erase.1 hy
    refine Finset.mem_erase.2 ⟨?_, ?_⟩
    · intro hr
      exact hn (congrArg σ hr ▸ (by simpa using hyS : σ (σ.symm y) ∈ S))
    · by_contra hn'
      have hey : y ∈ entries σ S := Finset.mem_filter.2 ⟨hyS, hn'⟩
      exact hyx (Finset.mem_singleton.1 (he ▸ hey)))
  have : x ∈ S.erase x := hfull (hsub hxS)
  simp at this

noncomputable def insertionPositions (σ : Equiv.Perm V) (S T : Finset V) : Finset (V × V) := by
  classical
  exact (T ×ˢ entries σ S).filter (fun p => p.1 ≠ p.2)

omit [Fintype V] in
theorem unequal_pairs_card (S T : Finset V) :
    ((S ×ˢ T).filter (fun p => p.1 ≠ p.2)).card + (S ∩ T).card = S.card * T.card := by
  classical
  let diag := (S ∩ T).image (fun x => (x, x))
  have he : diag = (S ×ˢ T).filter (fun p => ¬ p.1 ≠ p.2) := by
    ext ⟨x, y⟩
    simp only [diag, Finset.mem_image, Finset.mem_inter, Finset.mem_product, Finset.mem_filter,
      Prod.mk.injEq, not_not, and_assoc]
    constructor
    · rintro ⟨z, hz, ht, rfl, rfl⟩
      exact ⟨hz, ht, rfl⟩
    · rintro ⟨hz, ht, rfl⟩
      exact ⟨x, hz, ht, rfl, rfl⟩
  have hd : diag.card = (S ∩ T).card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have ha := Finset.card_filter_add_card_filter_not (s := S ×ˢ T)
    (fun p => p.1 ≠ p.2)
  rw [← he, hd, Finset.card_product] at ha
  exact ha

omit [Fintype V] in
theorem insertionPositions_count (σ : Equiv.Perm V) (S T : Finset V) :
    (insertionPositions σ S T).card + (entries σ S ∩ T).card = (entries σ S).card * T.card := by
  rw [Finset.inter_comm, Nat.mul_comm]
  exact unequal_pairs_card T (entries σ S)

end

end ReidProof

/- PathCuts -/
namespace ReidProof

theorem steps_append {V : Type} (p q : List V) (hp : p ≠ []) (hq : q ≠ []) :
    steps (p ++ q) = steps p ++ [(p.getLast hp, q.head hq)] ++ steps q := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons x p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact (hq rfl).elim
      | cons y q => rfl
    | cons y t =>
      have htail := ih (by simp : y :: t ≠ [])
      simp only [List.cons_append, steps, List.getLast_cons_cons]
      change (x, y) :: steps ((y :: t) ++ q) = _
      rw [htail]

def upSteps {V : Type} [DecidableEq V] (S : Finset V) (p : List V) : List (V × V) :=
  (steps p).filter (fun e => decide (e.1 ∈ S ∧ e.2 ∉ S))

theorem chain_no_exit {V : Type} [DecidableEq V] (S : Finset V) (p : List V)
    (h : upSteps S p = []) : p.IsChain (fun x y => x ∈ S → y ∈ S) := by
  rw [isChain_iff_steps]
  intro e he hx
  by_contra hy
  have hmem : e ∈ upSteps S p := by simp [upSteps, he, hx, hy]
  rw [h] at hmem
  simp at hmem

theorem chain_starts_in {V : Type} {S : Finset V} {p : List V} {a : V}
    (hh : p.head? = some a) (ha : a ∈ S) (hc : p.IsChain (fun x y => x ∈ S → y ∈ S)) :
    ∀ v ∈ p, v ∈ S := by
  induction p generalizing a with
  | nil => simp at hh
  | cons x p ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst a
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ha
    · cases p with
      | nil => simp at hv
      | cons y t =>
        obtain ⟨hxy, hchain⟩ := List.isChain_cons_cons.1 hc
        exact ih rfl (hxy ha) hchain v hv

theorem chain_ends_out {V : Type} {S : Finset V} {p : List V} {b : V}
    (hh : p.getLast? = some b) (hb : b ∉ S) (hc : p.IsChain (fun x y => x ∈ S → y ∈ S)) :
    ∀ v ∈ p, v ∉ S := by
  induction p with
  | nil => simp
  | cons x p ih =>
    cases p with
    | nil =>
      have he : x = b := by simpa using hh
      simpa [he] using hb
    | cons y t =>
      obtain ⟨hxy, hchain⟩ := List.isChain_cons_cons.1 hc
      have htail := ih (by simpa using hh) hchain
      have hx : x ∉ S := fun h => htail y List.mem_cons_self (hxy h)
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hx
      · exact htail v hv

theorem one_upStep_split {V : Type} [DecidableEq V] {S : Finset V} {p : List V} {a b : V}
    (hh : p.head? = some a) (hl : p.getLast? = some b) (ha : a ∈ S) (hb : b ∉ S)
    {e : V × V} (hstep : upSteps S p = [e]) :
    ∃ l r : List V, ∃ (hnl : l ≠ []) (hnr : r ≠ []),
      p = l ++ r ∧ (∀ v ∈ l, v ∈ S) ∧ (∀ v ∈ r, v ∉ S) ∧
        (l.getLast hnl, r.head hnr) = e := by
  let inside := fun x : V => decide (x ∈ S)
  let l := p.takeWhile inside
  let r := p.dropWhile inside
  have he : l ++ r = p := List.takeWhile_append_dropWhile
  have hls : ∀ v ∈ l, v ∈ S := fun v hv => by
    simpa [inside] using List.mem_takeWhile_imp hv
  have hnl : l ≠ [] := by
    cases p with
    | nil => simp at hh
    | cons x t =>
      have hx : x = a := by simpa using hh
      subst x
      simp [l, inside, ha]
  have hnr : r ≠ [] := by
    intro hn
    have hbl : b ∈ l := by
      have hbp : b ∈ p := List.mem_of_mem_getLast? (by simp [hl])
      rw [← he, hn, List.append_nil] at hbp
      exact hbp
    exact hb (hls b hbl)
  have hlastL : l.getLast hnl ∈ S := hls _ (List.getLast_mem hnl)
  have hheadR : r.head hnr ∉ S := by
    have hnot := List.head_dropWhile_not inside hnr
    simpa [inside, r] using hnot
  have hdec : upSteps S l ++ [(l.getLast hnl, r.head hnr)] ++ upSteps S r = [e] := by
    rw [← he, upSteps, steps_append l r hnl hnr, List.filter_append, List.filter_append] at hstep
    simpa [upSteps, hlastL, hheadR] using hstep
  have hlen := congrArg List.length hdec
  simp only [List.length_append, List.length_singleton] at hlen
  have hnilL : upSteps S l = [] := List.length_eq_zero_iff.1 (by omega)
  have hnilR : upSteps S r = [] := List.length_eq_zero_iff.1 (by omega)
  have hrl : r.getLast? = some b := by rw [← he, List.getLast?_append_of_ne_nil _ hnr] at hl; exact hl
  have hrs := chain_ends_out hrl hb (chain_no_exit S r hnilR)
  exact ⟨l, r, hnl, hnr, he.symm, hls, hrs, by simpa [hnilL, hnilR] using hdec⟩

theorem steps_map_fst {V : Type} (p : List V) : (steps p).map Prod.fst = p.dropLast := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y p _ ih => simp [steps, ih]

theorem steps_nodup {V : Type} {p : List V} (hn : p.Nodup) : (steps p).Nodup := by
  apply List.Nodup.of_map (f := Prod.fst)
  rw [steps_map_fst]
  exact hn.sublist (List.dropLast_sublist p)

theorem steps_first_mem {V : Type} {p : List V} {e : V × V} (he : e ∈ steps p) : e.1 ∈ p := by
  have hm : e.1 ∈ (steps p).map Prod.fst := List.mem_map.2 ⟨e, he, rfl⟩
  rw [steps_map_fst] at hm
  exact (List.dropLast_sublist p).subset hm

theorem steps_length {V : Type} (p : List V) : (steps p).length = p.length - 1 := by
  simpa only [List.length_map, List.length_dropLast] using congrArg List.length (steps_map_fst p)

theorem steps_eq_zip_tail {V : Type} (p : List V) : steps p = p.zip p.tail := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y p _ ih =>
    change (x, y) :: steps (y :: p) = (x, y) :: (y :: p).zip p
    rw [ih]
    rfl

theorem steps_unique_next {V : Type} {p : List V} (hn : p.Nodup) {a b c : V}
    (hb : (a, b) ∈ steps p) (hc : (a, c) ∈ steps p) : b = c := by
  rw [steps_eq_zip_tail] at hb hc
  exact zip_left_unique hn hb hc

theorem steps_unique_prev {V : Type} {p : List V} (hn : p.Nodup) {a b c : V}
    (ha : (a, c) ∈ steps p) (hb : (b, c) ∈ steps p) : a = b := by
  rw [steps_eq_zip_tail] at ha hb
  have h₁ : (c, a) ∈ p.tail.zip p := by
    rw [← List.zip_swap p p.tail]
    exact List.mem_map.2 ⟨(a, c), ha, rfl⟩
  have h₂ : (c, b) ∈ p.tail.zip p := by
    rw [← List.zip_swap p p.tail]
    exact List.mem_map.2 ⟨(b, c), hb, rfl⟩
  exact zip_left_unique hn.tail h₁ h₂

theorem length_eq_two_of_endpoint_step {V : Type} {p : List V} {a b : V}
    (hn : p.Nodup) (hh : p.head? = some a) (hl : p.getLast? = some b)
    (he : (a, b) ∈ steps p) : p.length = 2 := by
  cases p with
  | nil => simp [steps] at he
  | cons x q =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst x
    cases q with
    | nil => simp [steps] at he
    | cons y t =>
      rw [steps, List.mem_cons] at he
      rcases he with hm | he
      · have hy : y = b := (congrArg Prod.snd hm).symm
        subst y
        cases t with
        | nil => rfl
        | cons z t =>
          have hl' : (z :: t).getLast? = some b := by simpa using hl
          exact ((List.nodup_cons.1 (List.nodup_cons.1 hn).2).1
            (List.mem_of_mem_getLast? (by simp [hl']))).elim
      · exact ((List.nodup_cons.1 hn).1 (steps_first_mem he)).elim

@[simp] theorem mem_upSteps {V : Type} [DecidableEq V] {S : Finset V} {p : List V}
    {e : V × V} : e ∈ upSteps S p ↔ e ∈ steps p ∧ e.1 ∈ S ∧ e.2 ∉ S := by
  simp [upSteps]

theorem upSteps_empty_of_stays {V : Type} [DecidableEq V] {S : Finset V} {p : List V}
    (hc : p.IsChain (fun x y => x ∈ S → y ∈ S)) : upSteps S p = [] := by
  by_contra hn
  have hmem := List.head_mem hn
  obtain ⟨he, hx, hy⟩ := mem_upSteps.1 hmem
  exact hy ((isChain_iff_steps _ _).1 hc _ he hx)

theorem steps_reverse {V : Type} (p : List V) :
    steps p.reverse = (steps p).reverse.map Prod.swap := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y t _ ih =>
    rw [List.reverse_cons, steps_append _ _ (by simp) (by simp), ih]
    simp [steps]

theorem upSteps_reverse_compl {n : ℕ} (L : Finset (Fin n)) (p : List (Fin n)) :
    upSteps Lᶜ p.reverse = (upSteps L p).reverse.map Prod.swap := by
  classical
  unfold upSteps
  rw [steps_reverse, List.filter_map, List.filter_reverse]
  have hf : (fun e : Fin n × Fin n => decide (e.1 ∈ Lᶜ ∧ e.2 ∉ Lᶜ)) ∘ Prod.swap =
      (fun e => decide (e.1 ∈ L ∧ e.2 ∉ L)) := by
    funext e
    simp [Bool.and_comm]
  rw [hf]

end ReidProof

/- CoreInsertions -/
namespace ReidProof

theorem entry_or_head_mem {V : Type} [DecidableEq V] {S : Finset V}
    {p : List V} (hn : p ≠ []) (hm : ∃ x ∈ p, x ∈ S) :
    (∃ l r : List V, ∃ hl : l ≠ [], ∃ hr : r ≠ [], p = l ++ r ∧
      l.getLast hl ∉ S ∧ r.head hr ∈ S) ∨ p.head hn ∈ S := by
  by_cases hchain : p.IsChain (fun x y => y ∈ S → x ∈ S)
  · right
    by_contra hhead
    obtain ⟨x, hx, hxS⟩ := hm
    have hlast : p.reverse.getLast? = some (p.head hn) := by
      rw [List.getLast?_eq_head?_reverse, List.reverse_reverse, List.head?_eq_some_head hn]
    have hchainS : p.reverse.IsChain (fun x y => x ∈ S → y ∈ S) := List.isChain_reverse.2 hchain
    exact (chain_ends_out hlast hhead hchainS x (List.mem_reverse.2 hx)) hxS
  · left
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hchain
    push Not at hchain
    obtain ⟨x, y, l, r, he, hy, hx⟩ := hchain
    refine ⟨l ++ [x], y :: r, by simp, by simp, ?_, ?_, hy⟩
    · simpa only [List.append_assoc, List.singleton_append] using he
    · simpa using hx

theorem split_at_later_vertex {V : Type} {p : List V} {x y : V}
    (hx : p.head? = some x) (hy : y ∈ p) (hne : x ≠ y) :
    ∃ l r : List V, l ≠ [] ∧ p = l ++ y :: r := by
  obtain ⟨l, r, he⟩ := List.mem_iff_append.1 hy
  refine ⟨l, r, ?_, he⟩
  rintro rfl
  rw [he] at hx
  exact hne (by simpa [eq_comm] using hx)

theorem rotate_splice_preserves_order {V : Type} (p q : List V) :
    ((p ++ q : List V) : Cycle V) = (q ++ p : List V) :=
  Cycle.coe_eq_coe.2 ⟨p.length, List.rotate_append_length_eq p q⟩

theorem formPerm_symm_at_split {V : Type} [DecidableEq V] {l r : List V} {y : V}
    (hl : l ≠ []) (hn : (l ++ y :: r).Nodup) :
    (l ++ y :: r).formPerm.symm y = l.getLast hl := by
  apply (l ++ y :: r).formPerm.injective
  rw [Equiv.apply_symm_apply]
  have hrot := List.formPerm_rotate (l ++ y :: r) hn l.length
  rw [List.rotate_append_length_eq] at hrot
  rw [← hrot]
  change y = (y :: (r ++ l)).formPerm (l.getLast hl)
  have he : (y :: (r ++ l)).getLast (by simp) = l.getLast hl := by
    exact List.getLast_append_of_ne_nil (l := y :: r) (by simp) hl
  rw [← he, List.formPerm_apply_getLast]

theorem formPerm_orbit_on_vertices {V : Type} [DecidableEq V] {p : List V} (hn : p.Nodup)
    {x y : V} (hx : x ∈ p) (hy : y ∈ p) : ∃ k : ℕ, (p.formPerm.symm^[k]) x = y := by
  have hf : p.formPerm⁻¹.IsCycleOn (p.toFinset : Set V) := by simpa using hn.isCycleOn_formPerm.inv
  obtain ⟨k, _, hk⟩ := hf.exists_pow_eq
    (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hy)
  refine ⟨k, ?_⟩
  change ((⇑(p.formPerm⁻¹))^[k]) x = y
  simpa only [Equiv.Perm.coe_pow] using hk

theorem formPerm_eq_of_cycle_eq {V : Type} [DecidableEq V] {p q : List V}
    (hn : p.Nodup) (h : (p : Cycle V) = q) : p.formPerm = q.formPerm := by
  obtain ⟨i, hi⟩ := Cycle.coe_eq_coe.1 h
  rw [← hi, List.formPerm_rotate _ hn]

theorem mem_edgeList_formPerm {V : Type} [DecidableEq V] {p : List V} (hn : p.Nodup)
    {x y : V} : (x, y) ∈ edgeList p ↔ x ∈ p ∧ p.formPerm x = y := by
  constructor
  · intro he
    obtain ⟨i, hi, hxy⟩ := List.mem_iff_getElem.1 he
    have hi' : i < p.length := by simpa only [edgeList_length] using hi
    have hp : p[i]'hi' = x := by
      simpa [edgeList] using congrArg Prod.fst hxy
    have hq : (p.rotate 1)[i]'(by simpa [List.length_rotate] using hi') = y := by
      simpa [edgeList] using congrArg Prod.snd hxy
    refine ⟨List.mem_iff_getElem.2 ⟨i, hi', hp⟩, ?_⟩
    rw [← hp, List.formPerm_apply_getElem p hn]
    simpa only [List.getElem_rotate, Nat.add_comm 1 i] using hq
  · rintro ⟨hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    refine List.mem_iff_getElem.2 ⟨i, by simpa only [edgeList_length] using hi, ?_⟩
    simp [edgeList, List.getElem_rotate, List.formPerm_apply_getElem p hn]

end ReidProof

/- NonclosedRepair -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem predecessor_successor (v : Fin 3) : predecessor (successor v) = v := by
  fin_cases v <;> decide

theorem predecessor_predecessor_eq (v : Fin 3) : predecessor (predecessor v) = successor v := by
  fin_cases v <;> decide

omit [Fintype V] [DecidableEq V] in
private theorem split_endpoints {q l r : List V} (hqn : q ≠ []) (hln : l ≠ []) (hrn : r ≠ [])
    (he : q = l ++ r) : l.head hln = q.head hqn ∧ r.getLast hrn = q.getLast hqn := by
  have hhead : l.head? = q.head? := by rw [he, List.head?_append_of_ne_nil _ hln]
  have hlast : r.getLast? = q.getLast? := by rw [he, List.getLast?_append_of_ne_nil _ hrn]
  rw [List.head?_eq_some_head hln, List.head?_eq_some_head hqn] at hhead
  rw [List.getLast?_eq_some_getLast hrn, List.getLast?_eq_some_getLast hqn] at hlast
  exact ⟨Option.some.inj hhead, Option.some.inj hlast⟩

theorem remaining_core_length {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card)
    {q : List V} {v : Fin 3} (hq : q ∈ corePaths D) (hd : hasDeficit D q v)
    (hNo : extension D q v = none) : 3 ≤ q.length := by
  classical
  obtain ⟨hn, hqn, _⟩ := mem_corePaths.1 hq
  have htwo := (extension_none_large hdeg hNo).2.2
  let z := q.getLast hqn
  have hz := (hd z (by simp [z, List.getLast?_eq_some_getLast hqn])).2
  have hzN : z ∉ coreNeighbors D (successor v) := fun h =>
    (hOrient (.inr z) (.inl (successor v)) (by simp)).1 hz (Finset.mem_filter.1 h).2
  have hs : insideCore D q (successor v) ⊆ q.toFinset.erase z := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.1 hx
    exact Finset.mem_erase.2 ⟨fun he => hzN (he ▸ hx₁), hx₂⟩
  have hle := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem (List.mem_toFinset.2 (List.getLast_mem hqn)),
    List.toFinset_card_of_nodup hn] at hle
  omega

def RepairShape (D : TriangleVertex V → TriangleVertex V → Prop) (q : List V) (v : Fin 3)
    (p : List (TriangleVertex V)) : Prop :=
  (∃ l r : List V, r ≠ [] ∧ l ≠ [] ∧ p = typeOne v l r) ∨
  (∃ l r : List V, r ≠ [] ∧ l ≠ [] ∧ p = typeTwo (successor v) l r) ∨
  ((insideCore D q v).card ≤ 1 ∧ ∃ l r : List V, r ≠ [] ∧ l ≠ [] ∧ p = typeOne (predecessor v) l r)

theorem repair_one_deficit {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x))
    (hTri : ∀ v, D (.inl v) (.inl (successor v))) (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card)
    {q : List V} {v : Fin 3} (hq : q ∈ corePaths D) (hv : v ∈ firstLabels D q)
    (hd : hasDeficit D q v) (hNo : extension D q v = none) :
    ∃ p ∈ positivePaths D Finset.univ (trianglePart V) (corePart V), p ∉ reservedOutputs D ∧
      ((coreVertices p : List V) : Cycle V) = q ∧ RepairShape D q v p := by
  classical
  obtain ⟨hn, hqn, hc⟩ := mem_corePaths.1 hq
  have hqLen := remaining_core_length hOrient hdeg hq hd hNo
  let first := q.head hqn
  let last := q.getLast hqn
  have hStart := mem_firstLabels.1 hv first (by simp [first, List.head?_eq_some_head hqn])
  have hEnd := hd last (by simp [last, List.getLast?_eq_some_getLast hqn])
  obtain ⟨_, hu₂, hw₂⟩ := extension_none_large hdeg hNo
  have hwNonempty : (insideCore D q (successor v)).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨xw, hxw⟩ := hwNonempty
  have someW : ∃ x ∈ q, x ∈ coreNeighbors D (successor v) :=
    ⟨xw, List.mem_toFinset.1 (Finset.mem_inter.1 hxw).2, (Finset.mem_inter.1 hxw).1⟩
  rcases entry_or_head_mem hqn someW with ⟨l, r, hln, hrn, he, hL, hR⟩ | hwFirst
  · obtain ⟨hhead, hlast⟩ := split_endpoints hqn hln hrn he
    have hValid : typeOne v l r ∈ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
      rw [he] at hc hn
      exact typeOne_output hTri v hln hrn hn hc.left_of_append hc.right_of_append
        (hhead.symm ▸ hStart)
        ((hOrient (.inr (l.getLast hln)) (.inl (successor v)) (by simp)).2
          (fun hh => hL (Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩))) (Finset.mem_filter.1 hR).2
    have hFree : typeOne v l r ∉ reservedOutputs D := by
      intro hh
      obtain ⟨d, hOut, hr, _⟩ := reserved_typeOne_cases hh
      have hdz : d = last := by simpa [hr, last] using hlast
      exact (hOrient (.inr last) (.inl (successor v)) (by simp)).1 hEnd.2
        (hdz ▸ (Finset.mem_filter.1 (Finset.mem_sdiff.1 hOut).1).2)
    exact ⟨typeOne v l r, hValid, hFree, by rw [coreVertices_typeOne, ← he], Or.inl ⟨l, r, hrn, hln, rfl⟩⟩
  have hwStart : D (.inl (successor v)) (.inr first) := (Finset.mem_filter.1 hwFirst).2
  by_cases hLate : ∃ x ∈ q, x ≠ first ∧ D (.inl v) (.inr x)
  · obtain ⟨x, hx, hne, hvx⟩ := hLate
    obtain ⟨l, t, hln, he⟩ := split_at_later_vertex (List.head?_eq_some_head hqn) hx (Ne.symm hne)
    let r := x :: t
    change q = l ++ r at he
    have hrn : r ≠ [] := by simp [r]
    obtain ⟨hhead, hlast⟩ := split_endpoints hqn hln hrn he
    have hnd : (r ++ l).Nodup := by
      rw [he] at hn
      exact List.nodup_append_comm.1 hn
    have hValid : typeOne v r l ∈ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
      rw [he] at hc
      exact typeOne_output hTri v hrn hln hnd hc.right_of_append hc.left_of_append hvx
        (hlast.symm ▸ hEnd.2) (hhead.symm ▸ hwStart)
    have hOrder : ((l ++ r : List V) : Cycle V) = (r ++ l : List V) := rotate_splice_preserves_order l r
    by_cases hPaid : typeOne v r l ∈ reservedOutputs D
    · obtain ⟨d, _, hld, hOut⟩ := reserved_typeOne_cases hPaid
      have hdf : d = first := by simpa [hld, first] using hhead
      have hNotR : d ∉ r := by
        have hnd' : (l ++ r).Nodup := List.nodup_append_comm.2 hnd
        rw [hld] at hnd'
        exact fun hmem => List.disjoint_left.1 (List.disjoint_of_nodup_append hnd') (by simp) hmem
      have hdu : D (.inr d) (.inl (predecessor v)) := by
        apply (hOrient (.inr d) (.inl (predecessor v)) (by simp)).2
        intro hbad
        have hOutMem : d ∈ outsideCore D r (predecessor v) := Finset.mem_sdiff.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hbad⟩, fun hm => hNotR (List.mem_toFinset.1 hm)⟩
        rw [hOut] at hOutMem
        exact Finset.notMem_empty _ hOutMem
      have hnR : 2 ≤ r.length := by
        rw [he, hld, List.length_append, List.length_singleton] at hqLen
        omega
      let p := typeTwo (successor v) [d] r
      have hGood : p ∈ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
        rw [he] at hc
        apply typeTwo_output hTri (successor v) (by simp) hrn
          (by simpa [hld] using List.nodup_append_comm.2 hnd)
          (List.IsChain.singleton d) hc.right_of_append (hdf.symm ▸ hwStart)
        · rwa [successor_successor]
        · rwa [predecessor_successor]
      have hFree : p ∉ reservedOutputs D := by
        intro hp
        obtain ⟨c, _, hr⟩ := reserved_typeTwo_cases (by simp) hp
        simp [hr] at hnR
      exact ⟨p, hGood, hFree, by simp only [p, coreVertices_typeTwo, ← hld, ← he],
        Or.inr (Or.inl ⟨[d], r, hrn, by simp, rfl⟩)⟩
    · exact ⟨typeOne v r l, hValid, hPaid, by simpa only [coreVertices_typeOne, ← he] using hOrder.symm,
        Or.inl ⟨r, l, hln, hrn, rfl⟩⟩
  · have hSmall : (insideCore D q v).card ≤ 1 := by
      have hsub : insideCore D q v ⊆ {first} := by
        intro x hx
        obtain ⟨h₁, h₂⟩ := Finset.mem_inter.1 hx
        apply Finset.mem_singleton.2
        by_contra hne
        exact hLate ⟨x, List.mem_toFinset.1 h₂, hne, (Finset.mem_filter.1 h₁).2⟩
      simpa using Finset.card_le_card hsub
    have hLateU : ∃ x ∈ q, x ≠ first ∧ D (.inl (predecessor v)) (.inr x) := by
      by_contra hh
      have hsub : insideCore D q (predecessor v) ⊆ {first} := by
        intro x hx
        obtain ⟨h₁, h₂⟩ := Finset.mem_inter.1 hx
        apply Finset.mem_singleton.2
        by_contra hne
        exact hh ⟨x, List.mem_toFinset.1 h₂, hne, (Finset.mem_filter.1 h₁).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    obtain ⟨x, hx, hxNe, hux⟩ := hLateU
    obtain ⟨l, t, hln, he⟩ := split_at_later_vertex (List.head?_eq_some_head hqn) hx (Ne.symm hxNe)
    let r := x :: t
    change q = l ++ r at he
    have hrn : r ≠ [] := by simp [r]
    obtain ⟨hhead, hlast⟩ := split_endpoints hqn hln hrn he
    have hnd : (l ++ r).Nodup := by simpa only [← he] using hn
    have hlastNe : last ≠ first := by
      have ha := List.getLast_mem hrn
      have hb := List.head_mem hln
      change r.getLast hrn ∈ r at ha
      change l.head hln ∈ l at hb
      rw [hlast] at ha
      rw [hhead] at hb
      intro hh
      change q.getLast hqn = q.head hqn at hh
      rw [hh] at ha
      exact List.disjoint_left.1 (List.disjoint_of_nodup_append hnd) hb ha
    have hz : D (.inr last) (.inl v) :=
      (hOrient (.inr last) (.inl v) (by simp)).2 (fun hh => hLate ⟨last, List.getLast_mem hqn, hlastNe, hh⟩)
    let p := typeOne (predecessor v) r l
    have hGood : p ∈ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
      rw [he] at hc
      apply typeOne_output hTri (predecessor v) hrn hln (List.nodup_append_comm.1 hnd)
        hc.right_of_append hc.left_of_append hux
      · simpa only [successor_predecessor, hlast] using hz
      · simpa only [successor_predecessor, hhead] using hStart
    have hFree : p ∉ reservedOutputs D := by
      intro hp
      obtain ⟨d, _, hdL, hOut⟩ := reserved_typeOne_cases hp
      have hdf : d = first := by simpa [hdL, first] using hhead
      have hds : d ∈ coreNeighbors D (predecessor (predecessor v)) := by
        rw [predecessor_predecessor_eq, hdf]
        exact hwFirst
      have hsub := Finset.sdiff_eq_empty_iff_subset.1 hOut
      have hmem : d ∈ r := List.mem_toFinset.1 (hsub hds)
      have hdl : d ∈ l := by simp [hdL]
      exact List.disjoint_left.1 (List.disjoint_of_nodup_append hnd) hdl hmem
    have hOrder := (rotate_splice_preserves_order l r).symm
    exact ⟨p, hGood, hFree, by simpa only [p, coreVertices_typeOne, ← he] using hOrder,
      Or.inr (Or.inr ⟨hSmall, r, l, hln, hrn, rfl⟩)⟩

end

end ReidProof

/- NonclosedCover -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

def isInsertionWord (p : List (TriangleVertex V)) : Prop :=
  ∃ v : Fin 3, ∃ l r : List V, l ≠ [] ∧ r ≠ [] ∧ (p = typeOne v l r ∨ p = typeTwo v l r)

noncomputable def extraOutputs (D : TriangleVertex V → TriangleVertex V → Prop) : Finset (List (TriangleVertex V)) := by
  classical
  exact (positivePaths D Finset.univ (trianglePart V) (corePart V)).filter isInsertionWord

noncomputable def freeOnOrder (D : TriangleVertex V → TriangleVertex V → Prop) (c : Cycle V) :
    Finset (List (TriangleVertex V)) :=
  (extraOutputs D).filter (fun p => p ∉ reservedOutputs D ∧ (coreVertices p : Cycle V) = c)

noncomputable def openOnOrder (D : TriangleVertex V → TriangleVertex V → Prop) (c : Cycle V) :
    Finset (Σ _ : List V, Fin 3) := by
  classical
  exact (deficitKeys D).filter (fun p => extension D p.1 p.2 = none ∧ (p.1 : Cycle V) = c)

theorem repairShape_insertion {D : TriangleVertex V → TriangleVertex V → Prop} {q : List V} {v : Fin 3}
    {p : List (TriangleVertex V)} (h : RepairShape D q v p) : isInsertionWord p := by
  rcases h with ⟨l, r, hr, hl, h⟩ | ⟨l, r, hr, hl, h⟩ | ⟨_, l, r, hr, hl, h⟩
  · exact ⟨v, l, r, hl, hr, Or.inl h⟩
  · exact ⟨successor v, l, r, hl, hr, Or.inr h⟩
  · exact ⟨predecessor v, l, r, hl, hr, Or.inl h⟩

private theorem repairShape_index {D : TriangleVertex V → TriangleVertex V → Prop} {q : List V}
    {v w : Fin 3} {p : List (TriangleVertex V)} (hv : RepairShape D q v p) (hw : RepairShape D q w p)
    (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card) (hvN : extension D q v = none)
    (hwN : extension D q w = none) : v = w := by
  rcases hv with ⟨l, r, _, hl, h⟩ | ⟨l, r, _, hl, h⟩ | ⟨hvSmall, l, r, _, hl, h⟩ <;>
    rcases hw with ⟨l', r', _, hl', h'⟩ | ⟨l', r', _, hl', h'⟩ | ⟨hwSmall, l', r', _, hl', h'⟩
  · exact (typeOne_injective (h.symm.trans h')).1
  · exact (typeOne_ne_typeTwo v (successor w) l r l' r' hl' (h.symm.trans h')).elim
  · have he := (typeOne_injective (h.symm.trans h')).1
    have hd := (extension_none_large hdeg hvN).2.2
    rw [he, successor_predecessor] at hd
    omega
  · exact (typeOne_ne_typeTwo w (successor v) l' r' l r hl (h'.symm.trans h)).elim
  · simpa only [predecessor_successor] using congrArg predecessor (typeTwo_injective (h.symm.trans h')).1
  · exact (typeOne_ne_typeTwo (predecessor w) (successor v) l' r' l r hl (h'.symm.trans h)).elim
  · have he := (typeOne_injective (h'.symm.trans h)).1
    have hd := (extension_none_large hdeg hwN).2.2
    rw [he, successor_predecessor] at hd
    omega
  · exact (typeOne_ne_typeTwo (predecessor v) (successor w) l r l' r' hl' (h.symm.trans h')).elim
  · simpa only [successor_predecessor] using congrArg successor (typeOne_injective (h.symm.trans h')).1

theorem nonclosed_order_cover (D : TriangleVertex V → TriangleVertex V → Prop)
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hTri : ∀ v, D (.inl v) (.inl (successor v)))
    (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card) {q : List V} (hq : q ∈ corePaths D)
    {e : V × V} (he : e ∈ edgeList q) (hm : ¬ coreRelation D e.1 e.2) :
    (openOnOrder D q).card ≤ (freeOnOrder D q).card := by
  classical
  let source := openOnOrder D q
  let target := freeOnOrder D q
  have chooseRepair (key : source) : ∃ p : target, RepairShape D key.1.1 key.1.2 p := by
    obtain ⟨⟨r, v⟩, h⟩ := key
    obtain ⟨hkey, hNo, hc⟩ := Finset.mem_filter.1 h
    obtain ⟨hr, hv, hd⟩ := mem_deficitKeys.1 hkey
    obtain ⟨p, hGood, hFree, hOrder, hShape⟩ := repair_one_deficit hOrient hTri hdeg hr hv hd hNo
    have ht : p ∈ target := Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨hGood, repairShape_insertion hShape⟩, hFree, hOrder.trans hc⟩
    exact ⟨⟨p, ht⟩, hShape⟩
  choose f hf using chooseRepair
  have inj : Function.Injective f := by
    rintro ⟨⟨r, v⟩, hr⟩ ⟨⟨s, w⟩, hs⟩ h
    have h₁ := hf ⟨⟨r, v⟩, hr⟩
    have h₂ := hf ⟨⟨s, w⟩, hs⟩
    rw [← h] at h₂
    obtain ⟨hrKey, hrNo, hrOrder⟩ := Finset.mem_filter.1 hr
    obtain ⟨hsKey, hsNo, hsOrder⟩ := Finset.mem_filter.1 hs
    obtain ⟨hrN, _, hrC⟩ := mem_corePaths.1 (mem_deficitKeys.1 hrKey).1
    obtain ⟨hsN, _, hsC⟩ := mem_corePaths.1 (mem_deficitKeys.1 hsKey).1
    obtain ⟨hqN, _, hqC⟩ := mem_corePaths.1 hq
    have hrq : q = r := directed_linearization_unique_of_missing hqN hrN hrOrder.symm hqC hrC he hm
    have hsq : q = s := directed_linearization_unique_of_missing hqN hsN hsOrder.symm hqC hsC he hm
    subst r s
    have hvw := repairShape_index h₁ h₂ hdeg hrNo hsNo
    change v = w at hvw
    subst w
    rfl
  simpa only [source, target, Fintype.card_coe] using Fintype.card_le_of_injective f inj

end

end ReidProof

/- ClosedInsertions -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def freeTypeOneOn (D : TriangleVertex V → TriangleVertex V → Prop)
    (c : Cycle V) (v : Fin 3) : Finset (List (TriangleVertex V)) := by
  classical
  exact (freeOnOrder D c).filter (fun p => ∃ l r : List V, l ≠ [] ∧ r ≠ [] ∧ p = typeOne v l r)

private theorem closed_insert_at {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hTri : ∀ v, D (.inl v) (.inl (successor v)))
    {q : List V} (hNodup : q.Nodup) (hClosed : ∀ e ∈ edgeList q, coreRelation D e.1 e.2)
    (v : Fin 3) {x y : V}
    (hxy : (x, y) ∈ insertionPositions q.formPerm (insideCore D q (successor v)) (insideCore D q v)) :
    ∃ l r : List V, ∃ hl : l ≠ [], ∃ hr : r ≠ [],
      l.head hl = x ∧ r.head hr = y ∧ ((l ++ r : List V) : Cycle V) = q ∧
        typeOne v l r ∈ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
  classical
  obtain ⟨hprod, hne⟩ := Finset.mem_filter.1 hxy
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 hprod
  obtain ⟨hyMem, hyPrev⟩ := Finset.mem_filter.1 hy
  obtain ⟨hxS, hxQ⟩ := Finset.mem_inter.1 hx
  obtain ⟨hyS, hyQ⟩ := Finset.mem_inter.1 hyMem
  have hxQ' : x ∈ (q : Cycle V) := Cycle.mem_coe_iff.2 (List.mem_toFinset.1 hxQ)
  obtain ⟨r, ⟨hrOrder, hrHead⟩, _⟩ := linearization_with_head (Cycle.nodup_coe_iff.2 hNodup) hxQ'
  have hyQ' : y ∈ r := Cycle.mem_coe_iff.1 (hrOrder.symm ▸ Cycle.mem_coe_iff.2 (List.mem_toFinset.1 hyQ))
  have hrChain : r.IsChain (coreRelation D) := every_linearization_directed_of_all_edges hrOrder.symm hClosed
  have hrNodup : r.Nodup := Cycle.nodup_coe_iff.1 (hrOrder.symm ▸ Cycle.nodup_coe_iff.2 hNodup)
  obtain ⟨l, r', hln, he⟩ := split_at_later_vertex hrHead hyQ' hne
  rw [he] at hrOrder hrHead hrChain hrNodup
  have hly : l.head hln = x := by
    rw [List.head?_append_of_ne_nil _ hln, List.head?_eq_some_head hln] at hrHead
    exact Option.some.inj hrHead
  have hPrev : q.formPerm.symm y = l.getLast hln := by
    rw [← formPerm_eq_of_cycle_eq hrNodup hrOrder]
    exact formPerm_symm_at_split hln hrNodup
  have hPrevQ : q.formPerm.symm y ∈ q := by
    rw [hPrev]
    apply Cycle.mem_coe_iff.1
    rw [← hrOrder]
    exact Cycle.mem_coe_iff.2 (List.mem_append_left _ (List.getLast_mem hln))
  have hPrevS : l.getLast hln ∉ coreNeighbors D (successor v) := fun hh =>
    hyPrev (Finset.mem_inter.2 ⟨hPrev.symm ▸ hh, List.mem_toFinset.2 hPrevQ⟩)
  refine ⟨l, y :: r', hln, by simp, hly, rfl, hrOrder, ?_⟩
  exact typeOne_output hTri v hln (by simp) hrNodup hrChain.left_of_append hrChain.right_of_append
    (hly.symm ▸ (Finset.mem_filter.1 hxS).2)
    ((hOrient (.inr (l.getLast hln)) (.inl (successor v)) (by simp)).2
      (fun h => hPrevS (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))) (Finset.mem_filter.1 hyS).2

theorem closed_freeTypeOne_card {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hTri : ∀ v, D (.inl v) (.inl (successor v)))
    {q : List V} (hNodup : q.Nodup) (hClosed : ∀ e ∈ edgeList q, coreRelation D e.1 e.2)
    (v : Fin 3) :
    (insertionPositions q.formPerm (insideCore D q (successor v)) (insideCore D q v)).card ≤
      (freeTypeOneOn D q v).card +
        (follows q.formPerm (insideCore D q (successor v)) (insideCore D q v)).card := by
  classical
  let source := insertionPositions q.formPerm (insideCore D q (successor v)) (insideCore D q v)
  have ex (k : source) : ∃ l r : List V, ∃ hl : l ≠ [], ∃ hr : r ≠ [],
      l.head hl = k.1.1 ∧ r.head hr = k.1.2 ∧ ((l ++ r : List V) : Cycle V) = q ∧
        typeOne v l r ∈ positivePaths D Finset.univ (trianglePart V) (corePart V) :=
    closed_insert_at hOrient hTri hNodup hClosed v k.2
  choose left right hleft hright heads using ex
  let word := fun k : source => typeOne v (left k) (right k)
  let lost := (Finset.univ : Finset source).filter (fun k => word k ∈ reservedOutputs D)
  let free := (Finset.univ : Finset source).filter (fun k => word k ∉ reservedOutputs D)
  have hFree : free.card ≤ (freeTypeOneOn D q v).card := by
    apply Finset.card_le_card_of_injOn word
    · intro k hk
      have hUn := (Finset.mem_filter.1 hk).2
      have hGood := (heads k).2.2.2
      have hOrder := (heads k).2.2.1
      have hOrder' : ((coreVertices (word k) : List V) : Cycle V) = q := by
        simpa only [word, coreVertices_typeOne] using hOrder
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hGood,
        v, left k, right k, hleft k, hright k, Or.inl rfl⟩, hUn, hOrder'⟩,
        left k, right k, hleft k, hright k, rfl⟩
    · intro k _ j _ he
      obtain ⟨_, hL, hR⟩ := typeOne_injective he
      have hx := congrArg List.head? hL
      have hy := congrArg List.head? hR
      rw [List.head?_eq_some_head (hleft k), List.head?_eq_some_head (hleft j), (heads k).1, (heads j).1] at hx
      rw [List.head?_eq_some_head (hright k), List.head?_eq_some_head (hright j), (heads k).2.1, (heads j).2.1] at hy
      exact Subtype.ext (Prod.ext (Option.some.inj hx) (Option.some.inj hy))
  have hlost (k : source) (hk : word k ∈ reservedOutputs D) :
      q.formPerm.symm k.1.1 = k.1.2 := by
    obtain ⟨d, _, hr, _⟩ := reserved_typeOne_cases hk
    have hHead := (heads k).1
    have hRHead := (heads k).2.1
    have hOrder := (heads k).2.2.1
    have hd : d = k.1.2 := by simpa [hr] using hRHead
    rw [hr] at hOrder
    have hn : (left k ++ [d]).Nodup := Cycle.nodup_coe_iff.1 (hOrder.symm ▸ Cycle.nodup_coe_iff.2 hNodup)
    have hform := formPerm_eq_of_cycle_eq hn hOrder
    have hEnds : (left k ++ [d]).formPerm d = k.1.1 := by
      have hp : left k ≠ [] := hleft k
      have hHeadOpt : (left k).head? = some k.1.1 := (List.head?_eq_some_head hp).trans (congrArg some hHead)
      cases hll : left k with
      | nil => exact (hp hll).elim
      | cons a p =>
        have ha : a = k.1.1 := Option.some.inj (by simpa only [hll, List.head?_cons] using hHeadOpt)
        exact (List.formPerm_cons_concat_apply_last a d p).trans ha
    rw [hform, hd] at hEnds
    exact (Equiv.symm_apply_eq _).2 hEnds.symm
  have hLost : lost.card ≤ (follows q.formPerm (insideCore D q (successor v)) (insideCore D q v)).card := by
    apply Finset.card_le_card_of_injOn (fun k : source => k.1.1)
    · intro k hk
      have hp := Finset.mem_product.1 (Finset.mem_filter.1 k.2).1
      have hx := (Finset.mem_filter.1 hp.2).1
      exact Finset.mem_filter.2 ⟨hp.1, (hlost k (Finset.mem_filter.1 hk).2).symm ▸ hx⟩
    · intro k hk j hj he
      change k.1.1 = j.1.1 at he
      have hk' := hlost k (Finset.mem_filter.1 hk).2
      have hj' := hlost j (Finset.mem_filter.1 hj).2
      rw [he, hj'] at hk'
      exact Subtype.ext (Prod.ext he hk'.symm)
  have hs : lost.card + free.card = source.card := by
    simpa only [lost, free, Finset.card_univ, Fintype.card_coe] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset source))
        (fun k => word k ∈ reservedOutputs D)
  have hle := Nat.add_le_add hLost hFree
  rw [hs, Nat.add_comm] at hle
  exact hle

theorem freeTypeOne_sum_le (D : TriangleVertex V → TriangleVertex V → Prop) (c : Cycle V) :
    ∑ v, (freeTypeOneOn D c v).card ≤ (freeOnOrder D c).card := by
  classical
  have hd : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (freeTypeOneOn D c) := by
    intro v _ w _ hne
    change Disjoint (freeTypeOneOn D c v) (freeTypeOneOn D c w)
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨l, r, _, _, he⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨l', r', _, _, he'⟩ := (Finset.mem_filter.1 hq).2
    exact hne (typeOne_injective (he.symm.trans he')).1
  rw [← Finset.card_biUnion hd]
  exact Finset.card_le_card (by
    intro p hp
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.1 hp
    exact (Finset.mem_filter.1 hv).1)

end

end ReidProof

/- ClosedCoreBalance -/
namespace ReidProof

section

variable {V : Type} [DecidableEq V]

def deficitPositions (σ : Equiv.Perm V) (S : Fin 3 → Finset V) (v : Fin 3) : Finset V :=
  S v \ (follows σ (S (successor v)) (S v) ∪ follows σ (S (predecessor v)) (S v))

/-- The initial blocks and free insertion positions cover all demands of a closed core.
`paid` counts deficits already assigned an extension, even when that extension changes the
cyclic order. Each reserved insertion position is charged to its own possible start. -/
theorem closed_core_balance (σ : Equiv.Perm V) (U : Finset V) (S : Fin 3 → Finset V)
    (hσ : ∀ x ∈ U, ∀ y ∈ U, ∃ k : ℕ, (σ.symm^[k]) x = y)
    (hprev : ∀ x ∈ U, σ.symm x ∈ U) (hsub : ∀ v, S v ⊆ U)
    (paid : Fin 3 → ℕ) (balance : Fin 3 → ℤ)
    (hbase : ∀ v,
      3 * ((follows σ (S (successor v)) (S v)).card : ℤ) +
        (follows σ (S (predecessor v)) (S v)).card - (S v).card + paid v ≤ balance v)
    (hpositions : ∀ v, 2 ≤ (S (successor v)).card → (S (successor v)).card < U.card →
      2 * ((follows σ (S (successor v)) (S v)).card : ℤ) +
        (follows σ (S (predecessor v)) (S v)).card - (S v).card + paid v +
        (insertionPositions σ (S (successor v)) (S v)).card ≤ balance v)
    (hreserve : ∀ v, (S (successor v)).card ≤ 1 ∨ (S (predecessor v)).card ≤ 1 →
      (deficitPositions σ S v).card ≤ paid v) : 0 ≤ ∑ v, balance v := by
  classical
  let s := fun v => (S v).card
  let T := fun v w => (follows σ (S v) (S w)).card
  let K := fun v => (entries σ (S v)).card
  let J := fun v => (entries σ (S (successor v)) ∩ S v).card
  have ht (v w : Fin 3) : T v w ≤ s v := by
    change (follows σ (S v) (S w)).card ≤ (S v).card
    exact Finset.card_le_card_of_injOn σ.symm (by
      intro x hx
      exact (Finset.mem_filter.1 hx).2) σ.symm.injective.injOn
  have hb (v : Fin 3) (hsmall : s (successor v) ≤ 1 ∨ s (predecessor v) ≤ 1) :
      s v ≤ T (successor v) v + T (predecessor v) v + paid v := by
    have hU : follows σ (S (successor v)) (S v) ∪ follows σ (S (predecessor v)) (S v) ⊆ S v :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hd := Finset.card_sdiff_of_subset hU
    have hle := Finset.card_union_le (s := follows σ (S (successor v)) (S v))
      (t := follows σ (S (predecessor v)) (S v))
    have hmono := Finset.card_le_card hU
    have hcap := hreserve v hsmall
    unfold deficitPositions at hcap
    dsimp [s, T]
    omega
  apply closed_order_balance U.card s K J paid T balance (fun v => Finset.card_le_card (hsub v)) ht
  · intro v hf
    have he : S (successor v) = U := Finset.eq_of_subset_of_card_le (hsub _) (by rw [← hf])
    change (follows σ (S (successor v)) (S v)).card = (S v).card
    rw [he]
    have hf' : follows σ U (S v) = S v := Finset.filter_true_of_mem (fun x hx => hprev x (hsub v hx))
    rw [hf']
  · intro v hv hp
    have hn : (S (successor v)).Nonempty := Finset.card_pos.1 (by exact lt_of_lt_of_le (by decide) hv)
    have hn' : S (successor v) ≠ U := fun he => lt_irrefl _ (he ▸ hp)
    exact ⟨Finset.card_pos.2 (entries_nonempty σ hσ (hsub _) hn hn'),
      Finset.card_le_card Finset.inter_subset_left, Finset.card_le_card Finset.inter_subset_right⟩
  · intro v hs _ hK hJ
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hK
    have hjm : (entries σ (S (successor v)) ∩ S v).Nonempty := Finset.card_pos.1 (by
      change 0 < J v
      rw [hJ]
      decide)
    obtain ⟨y, hy⟩ := hjm
    have hp := Finset.mem_inter.1 hy
    have hyx := Finset.mem_singleton.1 (hx ▸ hp.1)
    subst y
    have hs' := entry_followed_inside σ hσ (hsub (successor v)) hs hx
    have hm : σ x ∈ follows σ (S v) (S (successor v)) := by
      exact Finset.mem_filter.2 ⟨hs', by simpa using hp.2⟩
    exact Finset.card_pos.2 ⟨σ x, hm⟩
  · exact hbase
  · intro v hv hp
    have hh := hpositions v hv hp
    have he := insertionPositions_count σ (S (successor v)) (S v)
    change (insertionPositions σ (S (successor v)) (S v)).card + J v = K (successor v) * s v at he
    have hZ : ((insertionPositions σ (S (successor v)) (S v)).card : ℤ) + J v =
      (K (successor v) : ℤ) * s v := by exact_mod_cast he
    change 2 * (T (successor v) v : ℤ) + T (predecessor v) v - s v + paid v +
      (insertionPositions σ (S (successor v)) (S v)).card ≤ balance v at hh
    nlinarith only [hh, hZ]
  · intro v hv
    have h := hb v (Or.inl hv)
    have hc := hbase v
    change 3 * (T (successor v) v : ℤ) + T (predecessor v) v - s v + paid v ≤ balance v at hc
    omega
  · intro v hv he
    have h := hb v (Or.inr hv)
    omega

end

end ReidProof

/- ClosedStarts -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def startsOnOrder (D : TriangleVertex V → TriangleVertex V → Prop)
    (c : Cycle V) (v : Fin 3) : Finset (List V) :=
  (corePaths D).filter (fun q => (q : Cycle V) = c ∧ v ∈ firstLabels D q)

@[simp] theorem mem_startsOnOrder {D : TriangleVertex V → TriangleVertex V → Prop}
    {c : Cycle V} {v : Fin 3} {q : List V} : q ∈ startsOnOrder D c v ↔
      q ∈ corePaths D ∧ (q : Cycle V) = c ∧ v ∈ firstLabels D q := by
  classical
  simp only [startsOnOrder, Finset.mem_filter]

private theorem onOrder_head_mem {D : TriangleVertex V → TriangleVertex V → Prop} {q r : List V}
    {v : Fin 3} {x : V} (h : r ∈ startsOnOrder D q v) (hx : r.head? = some x) : x ∈ insideCore D q v := by
  classical
  obtain ⟨_, hc, hv⟩ := mem_startsOnOrder.1 h
  have hrx : x ∈ (r : Cycle V) := Cycle.mem_coe_iff.2 (List.mem_of_head? hx)
  rw [hc] at hrx
  exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_firstLabels.1 hv x (by simp [hx])⟩,
    List.mem_toFinset.2 (Cycle.mem_coe_iff.1 hrx)⟩

private theorem onOrder_head_exists {D : TriangleVertex V → TriangleVertex V → Prop} {q : List V}
    (hn : q.Nodup) (hclosed : ∀ e ∈ edgeList q, coreRelation D e.1 e.2) {v : Fin 3} {x : V}
    (hx : x ∈ insideCore D q v) : ∃ r ∈ startsOnOrder D q v, r.head? = some x := by
  classical
  obtain ⟨hxV, hxC⟩ := Finset.mem_inter.1 hx
  obtain ⟨r, ⟨hOrder, hh⟩, _⟩ := linearization_with_head (Cycle.nodup_coe_iff.2 hn)
    (Cycle.mem_coe_iff.2 (List.mem_toFinset.1 hxC))
  have hrN : r.Nodup := Cycle.nodup_coe_iff.1 (hOrder.symm ▸ Cycle.nodup_coe_iff.2 hn)
  have hrNe : r ≠ [] := by rintro rfl; simp at hh
  have hrC := every_linearization_directed_of_all_edges hOrder.symm hclosed
  refine ⟨r, mem_startsOnOrder.2 ⟨mem_corePaths.2 ⟨hrN, hrNe, hrC⟩, hOrder, mem_firstLabels.2 ?_⟩, hh⟩
  intro y hy
  have hxy : x = y := by simpa [hh] using hy
  exact hxy ▸ (Finset.mem_filter.1 hxV).2

theorem sum_startsOnOrder {M : Type} [AddCommMonoid M] {D : TriangleVertex V → TriangleVertex V → Prop}
    {q : List V} (hn : q.Nodup) (hclosed : ∀ e ∈ edgeList q, coreRelation D e.1 e.2) (v : Fin 3)
    (F : List V → M) (G : V → M)
    (hscore : ∀ r ∈ startsOnOrder D q v, ∀ x, r.head? = some x → F r = G x) :
    (∑ r ∈ startsOnOrder D q v, F r) = ∑ x ∈ insideCore D q v, G x := by
  classical
  have hne {r : List V} (hr : r ∈ startsOnOrder D q v) : r ≠ [] :=
    (mem_corePaths.1 (mem_startsOnOrder.1 hr).1).2.1
  refine Finset.sum_bij (fun r hr => r.head (hne hr)) ?_ ?_ ?_ ?_
  · intro r hr
    exact onOrder_head_mem hr (List.head?_eq_some_head (hne hr))
  · intro r hr s hs he
    have hr' := mem_startsOnOrder.1 hr
    have hs' := mem_startsOnOrder.1 hs
    have hR := (mem_corePaths.1 hr'.1).1
    have hS := (mem_corePaths.1 hs'.1).1
    exact edgeSet_inj_of_head hR hS (List.head?_eq_some_head (hne hr))
      ((List.head?_eq_some_head (hne hs)).trans (congrArg some he.symm))
      (edgeSet_eq_of_cycle_eq (hr'.2.1.trans hs'.2.1.symm))
  · intro x hx
    obtain ⟨r, hr, he⟩ := onOrder_head_exists hn hclosed hx
    exact ⟨r, hr, Option.some.inj ((List.head?_eq_some_head (hne hr)).symm.trans he)⟩
  · intro r hr
    exact hscore r hr _ (List.head?_eq_some_head (hne hr))

omit [Fintype V] in
theorem last_is_prev_of_head {q r : List V} {x : V} (hn : r.Nodup)
    (hOrder : (r : Cycle V) = q) (hh : r.head? = some x) :
    r.getLast? = some (q.formPerm.symm x) := by
  cases r with
  | nil => simp at hh
  | cons y r =>
    have hy : y = x := by simpa using hh
    subst y
    rw [List.getLast?_eq_some_getLast (by simp), ← formPerm_eq_of_cycle_eq hn hOrder]
    congr 1
    apply (x :: r).formPerm.injective
    rw [Equiv.apply_symm_apply, List.formPerm_apply_getLast]

theorem closed_baseline_balance {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) {q : List V} (hn : q.Nodup)
    (hclosed : ∀ e ∈ edgeList q, coreRelation D e.1 e.2) (v : Fin 3) :
    (∑ r ∈ startsOnOrder D q v, ((3 : ℤ) - (demandsAt D r v).card)) =
      3 * ((follows q.formPerm (insideCore D q (successor v)) (insideCore D q v)).card : ℤ) +
        (follows q.formPerm (insideCore D q (predecessor v)) (insideCore D q v)).card - (insideCore D q v).card := by
  classical
  let S := insideCore D q v
  let T := insideCore D q (successor v)
  let U := insideCore D q (predecessor v)
  let σ := q.formPerm
  let score := fun x => 3 * (if σ.symm x ∈ T then (1 : ℤ) else 0) +
    (if σ.symm x ∈ U then (1 : ℤ) else 0) - 1
  have he := sum_startsOnOrder hn hclosed v (fun r => (3 : ℤ) - (demandsAt D r v).card) score (by
    intro r hr x hh
    have ⟨hrC, hOrder, _⟩ := mem_startsOnOrder.1 hr
    have hLast := last_is_prev_of_head (mem_corePaths.1 hrC).1 hOrder hh
    change (3 : ℤ) - (r.getLast?.elim ∅ (baselineDemand D v r)).card = score x
    rw [hLast]
    change (3 : ℤ) - (baselineDemand D v r (q.formPerm.symm x)).card = score x
    rw [card_baselineDemand]
    have hx := (Finset.mem_inter.1 (onOrder_head_mem hr hh)).2
    have hz : q.formPerm.symm x ∈ q := q.formPerm_mem_iff_mem.1 (by simpa using List.mem_toFinset.1 hx)
    have hSW : σ.symm x ∈ T ↔ D (.inl (successor v)) (.inr (σ.symm x)) := by
      simp [T, σ, insideCore, coreNeighbors, hz]
    have hSU : σ.symm x ∈ U ↔ D (.inl (predecessor v)) (.inr (σ.symm x)) := by
      simp [U, σ, insideCore, coreNeighbors, hz]
    have hw := (hOrient (.inr (σ.symm x)) (.inl (successor v)) (by simp)).trans (not_congr hSW.symm)
    have hu := (hOrient (.inr (σ.symm x)) (.inl (predecessor v)) (by simp)).trans (not_congr hSU.symm)
    change (3 : ℤ) - ↑((if D (.inr (σ.symm x)) (.inl (predecessor v)) then 1 else 0) +
      3 * (if D (.inr (σ.symm x)) (.inl (successor v)) then 1 else 0) : ℕ) = score x
    by_cases hW : σ.symm x ∈ T <;> by_cases hU : σ.symm x ∈ U <;> simp [score, hw, hu, hW, hU])
  rw [he]
  have hW : (∑ x ∈ S, if σ.symm x ∈ T then (1 : ℤ) else 0) = (follows σ T S).card :=
    Finset.sum_boole _ _
  have hU : (∑ x ∈ S, if σ.symm x ∈ U then (1 : ℤ) else 0) = (follows σ U S).card :=
    Finset.sum_boole _ _
  change ∑ x ∈ S, score x = _
  simp only [score, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hW, hU,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

end

end ReidProof

/- ClosedCover -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def paidStarts (D : TriangleVertex V → TriangleVertex V → Prop)
    (c : Cycle V) (v : Fin 3) : Finset (List V) := by
  classical
  exact (startsOnOrder D c v).filter (fun q => hasDeficit D q v ∧ (extension D q v).isSome)

theorem deficit_onOrder_iff {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x))
    {q r : List V} {v : Fin 3} (hr : r ∈ startsOnOrder D q v) {x : V} (hh : r.head? = some x) :
    hasDeficit D r v ↔ x ∈ deficitPositions q.formPerm (insideCore D q) v := by
  classical
  obtain ⟨hrC, hOrder, hfirst⟩ := mem_startsOnOrder.1 hr
  have rn := (mem_corePaths.1 hrC).1
  have hLast := last_is_prev_of_head rn hOrder hh
  let z := q.formPerm.symm x
  have hxR := List.mem_of_head? hh
  have hxQ : x ∈ q := Cycle.mem_coe_iff.1 (hOrder ▸ Cycle.mem_coe_iff.2 hxR)
  have hzQ : z ∈ q := q.formPerm_mem_iff_mem.1 (by simpa [z] using hxQ)
  have hva := mem_firstLabels.1 hfirst x (by simp [hh])
  have hS : x ∈ insideCore D q v := Finset.mem_inter.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hva⟩, List.mem_toFinset.2 hxQ⟩
  have HW := hOrient (.inr z) (.inl (successor v)) (by simp)
  have HU := hOrient (.inr z) (.inl (predecessor v)) (by simp)
  have hFollow (i : Fin 3) : x ∈ follows q.formPerm (insideCore D q i) (insideCore D q v) ↔
      D (.inl i) (.inr z) := by
    rw [follows, Finset.mem_filter]
    simp only [hS, true_and]
    change z ∈ insideCore D q i ↔ _
    simp [insideCore, coreNeighbors, hzQ]
  have hDef : hasDeficit D r v ↔ D (.inr z) (.inl (predecessor v)) ∧ D (.inr z) (.inl (successor v)) := by
    simp [hasDeficit, hLast, z]
  rw [hDef, HU, HW]
  simp [deficitPositions, hS, hFollow, and_comm]

theorem closed_paid_small {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card)
    {q : List V} (hn : q.Nodup) (hclosed : ∀ e ∈ edgeList q, coreRelation D e.1 e.2) (v : Fin 3)
    (hs : (insideCore D q (successor v)).card ≤ 1 ∨ (insideCore D q (predecessor v)).card ≤ 1) :
    (deficitPositions q.formPerm (insideCore D q) v).card ≤ (paidStarts D q v).card := by
  classical
  have hSum := sum_startsOnOrder hn hclosed v (fun r => if hasDeficit D r v then (1 : ℕ) else 0)
    (fun x => if x ∈ deficitPositions q.formPerm (insideCore D q) v then (1 : ℕ) else 0) (by
      intro r hr x hh
      simp only [deficit_onOrder_iff hOrient hr hh])
  have hsub : deficitPositions q.formPerm (insideCore D q) v ⊆ insideCore D q v := Finset.sdiff_subset
  have he := Finset.card_eq_sum_ite hsub
  rw [← hSum] at he
  rw [← Finset.natCast_card_filter (R := ℕ)] at he
  change (deficitPositions q.formPerm (insideCore D q) v).card = _ at he
  rw [he]
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hrO, hdef⟩ := Finset.mem_filter.1 hr
  refine Finset.mem_filter.2 ⟨hrO, hdef, ?_⟩
  have hSome : extension D r v ≠ none := by
    intro hNone
    have hlarge := (extension_none_large hdeg hNone).2
    have hOrder := (mem_startsOnOrder.1 hrO).2.1
    have hmem : r.toFinset = q.toFinset := by
      ext x
      simp only [List.mem_toFinset, ← Cycle.mem_coe_iff, hOrder]
    unfold insideCore at hlarge hs
    rw [hmem] at hlarge
    omega
  cases hext : extension D r v with
  | none => exact (hSome hext).elim
  | some p => rfl

theorem closed_order_cover {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hTri : ∀ v, D (.inl v) (.inl (successor v)))
    (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card) {q : List V} (hn : q.Nodup)
    (hclosed : ∀ e ∈ edgeList q, coreRelation D e.1 e.2) :
    (∑ v, ∑ r ∈ startsOnOrder D q v, (demandsAt D r v).card) ≤
      (∑ v, ∑ _ ∈ startsOnOrder D q v, 3) + (∑ v, (paidStarts D q v).card) +
        (freeOnOrder D q).card := by
  classical
  let σ := q.formPerm
  let S := insideCore D q
  let paid := fun v => (paidStarts D q v).card
  let balance := fun v : Fin 3 => (∑ r ∈ startsOnOrder D q v, ((3 : ℤ) - (demandsAt D r v).card)) +
    paid v + (freeTypeOneOn D q v).card
  have horbit (x : V) (hx : x ∈ q.toFinset) (y : V) (hy : y ∈ q.toFinset) :
      ∃ k : ℕ, (σ.symm^[k]) x = y := formPerm_orbit_on_vertices hn (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hy)
  have hprev (x : V) (hx : x ∈ q.toFinset) : σ.symm x ∈ q.toFinset :=
    List.mem_toFinset.2 (q.formPerm_mem_iff_mem.1 (by simpa [σ] using List.mem_toFinset.1 hx))
  have hnBal := closed_core_balance σ q.toFinset S horbit hprev (fun _ => Finset.inter_subset_right)
    paid balance (by
      intro v
      unfold balance
      rw [closed_baseline_balance hOrient hn hclosed]
      exact le_add_of_nonneg_right (Int.natCast_nonneg _)) (by
      intro v _ _
      unfold balance
      rw [closed_baseline_balance hOrient hn hclosed]
      have hcap := closed_freeTypeOne_card hOrient hTri hn hclosed v
      have hZ : ((insertionPositions σ (S (successor v)) (S v)).card : ℤ) ≤
          (freeTypeOneOn D q v).card + (follows σ (S (successor v)) (S v)).card := by exact_mod_cast hcap
      dsimp [σ, S] at hZ ⊢
      omega) (fun v hs => closed_paid_small hOrient hdeg hn hclosed v hs)
  let demanded := fun v : Fin 3 => ∑ r ∈ startsOnOrder D q v, (demandsAt D r v).card
  let supplied := fun v : Fin 3 => ∑ _ ∈ startsOnOrder D q v, (3 : ℕ)
  have hzForm (v : Fin 3) : balance v = (supplied v : ℤ) - demanded v + paid v +
      (freeTypeOneOn D q v).card := by
    simp only [balance, supplied, demanded, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_ofNat]
  simp only [hzForm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Nat.cast_sum] at hnBal
  have hF := freeTypeOne_sum_le D (q : Cycle V)
  have hProd : ((∑ v, demanded v) : ℤ) ≤ (∑ v, supplied v) + (∑ v, paid v) + (freeOnOrder D q).card := by
    have hFz : ((∑ v, (freeTypeOneOn D q v).card) : ℤ) ≤ (freeOnOrder D q).card := by exact_mod_cast hF
    push_cast at hnBal hFz ⊢
    omega
  exact_mod_cast hProd

end

end ReidProof

/- ShortCores -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

def neighborMultiplicity (S : Fin 3 → Finset V) (x : V) : ℕ :=
  ∑ v, if x ∈ S v then (1 : ℕ) else 0

def neighborBand (S : Fin 3 → Finset V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun x => neighborMultiplicity S x = k)

private theorem card_indicator (S : Finset V) : S.card = ∑ x, if x ∈ S then (1 : ℕ) else 0 := by
  rw [Finset.sum_boole]
  simp

private theorem short_core_pointwise (S : Fin 3 → Finset V) (x : V) :
    (∑ v, if x ∈ (S v \ S (successor v)) then (1 : ℕ) else 0) =
      (if x ∈ neighborBand S 1 then 1 else 0) + (if x ∈ neighborBand S 2 then 1 else 0) ∧
    (∑ v, if x ∈ (S v \ S (successor v)) ∩ S (predecessor v) then (1 : ℕ) else 0) =
      (if x ∈ neighborBand S 2 then 1 else 0) ∧
    neighborMultiplicity S x =
      (if x ∈ neighborBand S 1 then 1 else 0) + 2 * (if x ∈ neighborBand S 2 then 1 else 0) +
        3 * (if x ∈ neighborBand S 3 then 1 else 0) := by
  have hs₀ : successor 0 = 1 := rfl
  have hs₁ : successor 1 = 2 := rfl
  have hs₂ : successor 2 = 0 := rfl
  have hp₀ : predecessor 0 = 2 := rfl
  have hp₁ : predecessor 1 = 0 := rfl
  have hp₂ : predecessor 2 = 1 := rfl
  simp only [neighborBand, Finset.mem_filter, Finset.mem_univ, true_and, neighborMultiplicity,
    Fin.sum_univ_three, hs₀, hs₁, hs₂, hp₀, hp₁, hp₂]
  by_cases h₀ : x ∈ S 0 <;> by_cases h₁ : x ∈ S 1 <;> by_cases h₂ : x ∈ S 2 <;>
    simp [h₀, h₁, h₂]

theorem short_core_supply (S : Fin 3 → Finset V) (hdeg : ∀ v, 2 ≤ (S v).card) (paid : ℕ)
    (hpaid : paid ≤ (neighborBand S 1).card) :
    15 + paid ≤
      (∑ v, let d := S v \ S (successor v)
        d.card * (S (successor v)).card +
          (d.card * (S (predecessor v)).card - (d ∩ S (predecessor v)).card)) +
      2 * (neighborBand S 2).card + 9 * (neighborBand S 3).card := by
  classical
  let d := fun v => S v \ S (successor v)
  let overlap := fun v => (d v ∩ S (predecessor v)).card
  let c := fun v => (d v).card * (S (successor v)).card +
    ((d v).card * (S (predecessor v)).card - overlap v)
  have hdiff : (∑ v, (d v).card) = (neighborBand S 1).card + (neighborBand S 2).card := by
    simp only [card_indicator, d, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (short_core_pointwise S x).1
  have hover : (∑ v, overlap v) = (neighborBand S 2).card := by
    simp only [card_indicator, overlap, d]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (short_core_pointwise S x).2.1
  have hmembers : (∑ v, (S v).card) = (neighborBand S 1).card + 2 * (neighborBand S 2).card +
      3 * (neighborBand S 3).card := by
    simp only [card_indicator, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (short_core_pointwise S x).2.2
  have hdegSum : 6 ≤ ∑ v, (S v).card := by
    simpa [Fin.sum_univ_three] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
      (fun v _ => hdeg v)
  have pointwise (v : Fin 3) : 4 * (d v).card ≤ c v + overlap v := by
    have ho : overlap v ≤ (d v).card := Finset.card_le_card Finset.inter_subset_left
    have h₁ := Nat.mul_le_mul_left (d v).card (hdeg (successor v))
    have h₂ := Nat.mul_le_mul_left (d v).card (hdeg (predecessor v))
    have he : 4 * (d v).card = (d v).card * 2 + (d v).card * 2 := by ring
    unfold c
    omega
  have hbound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun v _ => pointwise v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdiff, hover] at hbound
  change 15 + paid ≤ (∑ v, c v) + 2 * (neighborBand S 2).card + 9 * (neighborBand S 3).card
  omega

end

end ReidProof

/- CoreScores -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def creditAt (D : TriangleVertex V → TriangleVertex V → Prop) (q : List V) (v : Fin 3) : ℕ := by
  classical
  exact if hasDeficit D q v ∧ (extension D q v).isSome then 1 else 0

noncomputable def coreScore (D : TriangleVertex V → TriangleVertex V → Prop) (q : List V) (v : Fin 3) : ℤ :=
  3 - (demandsAt D q v).card + creditAt D q v

theorem score_ge_of_not_open {D : TriangleVertex V → TriangleVertex V → Prop}
    {q : List V} {v : Fin 3} (hqn : q ≠ []) (h : hasDeficit D q v → extension D q v ≠ none) :
    0 ≤ coreScore D q v := by
  classical
  let z := q.getLast hqn
  have hl : q.getLast? = some z := List.getLast?_eq_some_getLast hqn
  have hd : hasDeficit D q v ↔ D (.inr z) (.inl (predecessor v)) ∧ D (.inr z) (.inl (successor v)) := by
    simp [hasDeficit, hl]
  unfold coreScore demandsAt creditAt
  rw [hl]
  change (0 : ℤ) ≤ 3 - (baselineDemand D v q z).card + _
  rw [card_baselineDemand, hd]
  by_cases hu : D (.inr z) (.inl (predecessor v)) <;> by_cases hw : D (.inr z) (.inl (successor v))
  · have he : (extension D q v).isSome := by
      have hne := h (hd.2 ⟨hu, hw⟩)
      cases hp : extension D q v with
      | none => exact (hne hp).elim
      | some p => rfl
    simp [hu, hw, he]
  all_goals simp [hu, hw]

theorem score_ge_minus_one {D : TriangleVertex V → TriangleVertex V → Prop}
    {q : List V} {v : Fin 3} (hqn : q ≠ []) : -1 ≤ coreScore D q v := by
  classical
  unfold coreScore demandsAt
  rw [List.getLast?_eq_some_getLast hqn]
  change (-1 : ℤ) ≤ 3 - (baselineDemand D v q (q.getLast hqn)).card + creditAt D q v
  rw [card_baselineDemand]
  split <;> split <;> omega

theorem short_score_nonneg {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card)
    {q : List V} {v : Fin 3} (hq : q ∈ corePaths D) (hShort : q.length ≤ 2) : 0 ≤ coreScore D q v := by
  apply score_ge_of_not_open (mem_corePaths.1 hq).2.1
  intro hd hn
  have hlong := remaining_core_length hOrient hdeg hq hd hn
  omega

theorem all_three_labels (i j : Fin 3) : i = j ∨ i = predecessor j ∨ i = successor j := by
  exact (show ∀ i j : Fin 3, i = j ∨ i = predecessor j ∨ i = successor j by decide) i j

theorem score_single_membership {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card)
    (x : V) (v : Fin 3) :
    coreScore D [x] v = if x ∈ coreNeighbors D (successor v) then
      if x ∈ coreNeighbors D (predecessor v) then (3 : ℤ) else 2 else 0 := by
  classical
  have hq : [x] ∈ corePaths D := by simp
  have hd : hasDeficit D [x] v ↔ ¬ x ∈ coreNeighbors D (predecessor v) ∧
      ¬ x ∈ coreNeighbors D (successor v) := by
    have hu := hOrient (.inr x) (.inl (predecessor v)) (by simp)
    have hw := hOrient (.inr x) (.inl (successor v)) (by simp)
    simp [hasDeficit, coreNeighbors, hu, hw]
  have he : hasDeficit D [x] v → (extension D [x] v).isSome := by
    intro hDef
    cases h : extension D [x] v with
    | none => have := remaining_core_length hOrient hdeg hq hDef h; simp at this
    | some p => rfl
  unfold coreScore demandsAt creditAt
  change (3 : ℤ) - (baselineDemand D v [x] x).card + _ = _
  rw [card_baselineDemand]
  have hMem (i : Fin 3) : x ∈ coreNeighbors D i ↔ D (.inl i) (.inr x) := by
    simp [coreNeighbors]
  have hu := (hOrient (.inr x) (.inl (predecessor v)) (by simp)).trans (not_congr (hMem _).symm)
  have hw := (hOrient (.inr x) (.inl (successor v)) (by simp)).trans (not_congr (hMem _).symm)
  by_cases hu' : x ∈ coreNeighbors D (predecessor v) <;> by_cases hw' : x ∈ coreNeighbors D (successor v)
  · simp [hu, hw, hu', hw', hd]
  · simp [hu, hw, hu', hw', hd]
  · simp [hu, hw, hu', hw', hd]
  · have hPaid := he (hd.2 ⟨hu', hw'⟩)
    simp [hu, hw, hu', hw', hd, hPaid]

theorem single_core_score_sum (D : TriangleVertex V → TriangleVertex V → Prop)
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card)
    (x : V) :
    (∑ v ∈ firstLabels D [x], coreScore D [x] v) =
      2 * (if x ∈ neighborBand (coreNeighbors D) 2 then (1 : ℤ) else 0) +
      9 * (if x ∈ neighborBand (coreNeighbors D) 3 then 1 else 0) := by
  classical
  have h₀ : successor 0 = 1 := rfl
  have h₁ : successor 1 = 2 := rfl
  have h₂ : successor 2 = 0 := rfl
  have h₃ : predecessor 0 = 2 := rfl
  have h₄ : predecessor 1 = 0 := rfl
  have h₅ : predecessor 2 = 1 := rfl
  have hlabel : firstLabels D [x] = Finset.univ.filter (fun v => x ∈ coreNeighbors D v) := by
    ext v
    simp [coreNeighbors]
  rw [hlabel, Finset.sum_filter]
  simp only [neighborBand, neighborMultiplicity, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.sum_univ_three, score_single_membership hOrient hdeg, h₀, h₁, h₂, h₃, h₄, h₅]
  by_cases hx₀ : x ∈ coreNeighbors D 0 <;> by_cases hx₁ : x ∈ coreNeighbors D 1 <;>
    by_cases hx₂ : x ∈ coreNeighbors D 2 <;> simp [hx₀, hx₁, hx₂]

end

end ReidProof

/- ShortInsertions -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def firstCoreOptions (D : TriangleVertex V → TriangleVertex V → Prop) (v : Fin 3) : Finset V :=
  coreNeighbors D v \ coreNeighbors D (successor v)

private def twoCoreTypeOneWord (p : Σ _ : Fin 3, V × V) : List (TriangleVertex V) :=
  typeOne p.1 [p.2.1] [p.2.2]

private def twoCoreTypeTwoWord (p : Σ _ : Fin 3, V × V) : List (TriangleVertex V) :=
  typeTwo p.1 [p.2.1] [p.2.2]

noncomputable def shortTypeOne (D : TriangleVertex V → TriangleVertex V → Prop) :
    Finset (List (TriangleVertex V)) := by
  classical
  exact (Finset.univ.sigma (fun v => firstCoreOptions D v ×ˢ coreNeighbors D (successor v))).image twoCoreTypeOneWord

noncomputable def shortTypeTwo (D : TriangleVertex V → TriangleVertex V → Prop) :
    Finset (List (TriangleVertex V)) := by
  classical
  exact (Finset.univ.sigma (fun v =>
    (firstCoreOptions D v ×ˢ coreNeighbors D (predecessor v)).filter (fun p => p.1 ≠ p.2))).image twoCoreTypeTwoWord

omit [Fintype V] [DecidableEq V] in
private theorem twoCoreTypeOneWord_injective : Function.Injective (twoCoreTypeOneWord (V := V)) := by
  rintro ⟨v, x, y⟩ ⟨w, x', y'⟩ he
  obtain ⟨rfl, h₁, h₂⟩ := typeOne_injective he
  have hx : x = x' := List.cons.inj h₁ |>.1
  have hy : y = y' := List.cons.inj h₂ |>.1
  subst x' y'
  rfl

omit [Fintype V] [DecidableEq V] in
private theorem twoCoreTypeTwoWord_injective : Function.Injective (twoCoreTypeTwoWord (V := V)) := by
  rintro ⟨v, x, y⟩ ⟨w, x', y'⟩ he
  obtain ⟨rfl, h₁, h₂⟩ := typeTwo_injective he
  have hx : x = x' := List.cons.inj h₁ |>.1
  have hy : y = y' := List.cons.inj h₂ |>.1
  subst x' y'
  rfl

theorem card_shortTypeOne (D : TriangleVertex V → TriangleVertex V → Prop) :
    (shortTypeOne D).card = ∑ v, (firstCoreOptions D v).card * (coreNeighbors D (successor v)).card := by
  classical
  rw [shortTypeOne, Finset.card_image_of_injective _ twoCoreTypeOneWord_injective, Finset.card_sigma]
  simp only [Finset.card_product]

theorem card_shortTypeTwo (D : TriangleVertex V → TriangleVertex V → Prop) :
    (shortTypeTwo D).card = ∑ v, ((firstCoreOptions D v).card * (coreNeighbors D (predecessor v)).card -
      (firstCoreOptions D v ∩ coreNeighbors D (predecessor v)).card) := by
  classical
  rw [shortTypeTwo, Finset.card_image_of_injective _ twoCoreTypeTwoWord_injective, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro v _
  have h := unequal_pairs_card (firstCoreOptions D v) (coreNeighbors D (predecessor v))
  omega

theorem shortType_disjoint (D : TriangleVertex V → TriangleVertex V → Prop) :
    Disjoint (shortTypeOne D) (shortTypeTwo D) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨⟨v, x, y⟩, _, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨⟨w, u, z⟩, _, h⟩ := Finset.mem_image.1 hq
  exact typeOne_ne_typeTwo v w [x] [y] [u] [z] (by simp) h.symm

theorem shortTypeOne_sub (D : TriangleVertex V → TriangleVertex V → Prop)
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x))
    (hTri : ∀ v, D (.inl v) (.inl (successor v))) :
    shortTypeOne D ⊆ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
  classical
  intro p hp
  unfold shortTypeOne at hp
  obtain ⟨⟨v, x, y⟩, hSource, hWord⟩ := Finset.mem_image.1 hp
  subst p
  obtain ⟨_, h⟩ := Finset.mem_sigma.1 hSource
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 h
  obtain ⟨hvx, hwx⟩ := Finset.mem_sdiff.1 hx
  have hne : x ≠ y := fun he => hwx (he ▸ hy)
  exact typeOne_output hTri v (by simp) (by simp) (by simp [hne])
    (List.IsChain.singleton x) (List.IsChain.singleton y) (Finset.mem_filter.1 hvx).2
    ((hOrient (.inr x) (.inl (successor v)) (by simp)).2
      (fun he => hwx (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩))) (Finset.mem_filter.1 hy).2

theorem shortTypeTwo_sub (D : TriangleVertex V → TriangleVertex V → Prop)
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x))
    (hTri : ∀ v, D (.inl v) (.inl (successor v))) :
    shortTypeTwo D ⊆ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
  classical
  intro p hp
  unfold shortTypeTwo at hp
  obtain ⟨⟨v, x, y⟩, hSource, hWord⟩ := Finset.mem_image.1 hp
  subst p
  obtain ⟨_, h⟩ := Finset.mem_sigma.1 hSource
  obtain ⟨hm, hne⟩ := Finset.mem_filter.1 h
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 hm
  obtain ⟨hvx, hwx⟩ := Finset.mem_sdiff.1 hx
  exact typeTwo_output hTri v (by simp) (by simp) (by simp [hne])
    (List.IsChain.singleton x) (List.IsChain.singleton y) (Finset.mem_filter.1 hvx).2
    ((hOrient (.inr x) (.inl (successor v)) (by simp)).2
      (fun he => hwx (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩))) (Finset.mem_filter.1 hy).2

end

end ReidProof

/- OutputPools -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def longFreeOutputs (D : TriangleVertex V → TriangleVertex V → Prop) :
    Finset (List (TriangleVertex V)) :=
  (extraOutputs D).filter (fun p => p ∉ reservedOutputs D ∧ 3 ≤ (coreVertices p).length)

noncomputable def shortFreeOutputs (D : TriangleVertex V → TriangleVertex V → Prop) :
    Finset (List (TriangleVertex V)) := (shortTypeOne D ∪ shortTypeTwo D) \ reservedOutputs D

noncomputable def shortReservedOutputs (D : TriangleVertex V → TriangleVertex V → Prop) :
    Finset (List (TriangleVertex V)) := (shortTypeOne D ∪ shortTypeTwo D) ∩ reservedOutputs D

private theorem separated_shape {D : TriangleVertex V → TriangleVertex V → Prop}
    {p : List (TriangleVertex V)} (h : p ∈ (separatedDemand D).image List.dropLast) :
    (triangleVertices p).length = 2 ∧ (initialTriangleVertices p).length = 1 := by
  classical
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨_, x, y, z, l, r, hl, _, rfl⟩ := Finset.mem_filter.1 hq
  rw [splitWord_eq_prefix]
  simp [labels_splitPrefix, initial_splitPrefix x y hl r]

omit [DecidableEq V] in
private theorem baseline_shape {D : TriangleVertex V → TriangleVertex V → Prop}
    {p : List (TriangleVertex V)} (h : p ∈ allBaselineSupply D) :
    initialTriangleVertices p = triangleVertices p := by
  classical
  obtain ⟨q, hq, hqSupply⟩ := Finset.mem_biUnion.1 h
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.1 hqSupply
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hv
  rw [initialTriangleVertices_supplyWord v (mem_corePaths.1 hq).2.1]
  simp [supplyWord]

omit [Fintype V] [DecidableEq V] in
private theorem insertion_shape {p : List (TriangleVertex V)} (h : isInsertionWord p) :
    (triangleVertices p).length = 3 ∧ (initialTriangleVertices p).length < 3 := by
  obtain ⟨v, l, r, hl, _, h | h⟩ := h
  · simp [h, initial_typeOne v hl r]
  · simp [h, initial_typeTwo v hl r]

private theorem separated_baseline_disjoint (D : TriangleVertex V → TriangleVertex V → Prop) :
    Disjoint ((separatedDemand D).image List.dropLast) (allBaselineSupply D) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨ha, hb⟩ := separated_shape hp
  have hc := congrArg List.length (baseline_shape hq)
  omega

private theorem baseline_separated_extra_disjoint (D : TriangleVertex V → TriangleVertex V → Prop) :
    Disjoint ((separatedDemand D).image List.dropLast ∪ allBaselineSupply D) (extraOutputs D) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hExtra
  have ⟨hn, hi⟩ := insertion_shape (Finset.mem_filter.1 hExtra).2
  rcases Finset.mem_union.1 hp with ha | hb
  · have h := (separated_shape ha).1
    omega
  · have h := congrArg List.length (baseline_shape hb)
    omega

private theorem reservedOutputs_extra (D : TriangleVertex V → TriangleVertex V → Prop)
    (hTri : ∀ v, D (.inl v) (.inl (successor v))) : reservedOutputs D ⊆ extraOutputs D := by
  classical
  intro p hp
  obtain ⟨q, hq, v, _, _, h⟩ := mem_reservedOutputs.1 hp
  have hqn := (mem_corePaths.1 hq).2.1
  refine Finset.mem_filter.2 ⟨reservedOutputs_sub hTri hp, ?_⟩
  rcases extension_shape h with ⟨d, _, h⟩ | ⟨_, _, d, _, h⟩
  · exact ⟨v, q, [d], hqn, by simp, Or.inr h⟩
  · exact ⟨v, q, [d], hqn, by simp, Or.inl h⟩

private theorem shortOutputs_extra (D : TriangleVertex V → TriangleVertex V → Prop)
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hTri : ∀ v, D (.inl v) (.inl (successor v))) :
    shortTypeOne D ∪ shortTypeTwo D ⊆ extraOutputs D := by
  classical
  intro p hp
  rcases Finset.mem_union.1 hp with h | h
  · obtain ⟨⟨v, x, y⟩, _, he⟩ := Finset.mem_image.1 h
    exact Finset.mem_filter.2 ⟨shortTypeOne_sub D hOrient hTri h, v, [x], [y], by simp, by simp, Or.inl he.symm⟩
  · obtain ⟨⟨v, x, y⟩, _, he⟩ := Finset.mem_image.1 h
    exact Finset.mem_filter.2 ⟨shortTypeTwo_sub D hOrient hTri h, v, [x], [y], by simp, by simp, Or.inr he.symm⟩

theorem shortOutputs_core_length {D : TriangleVertex V → TriangleVertex V → Prop}
    {p : List (TriangleVertex V)} (hp : p ∈ shortTypeOne D ∪ shortTypeTwo D) : (coreVertices p).length = 2 := by
  rcases Finset.mem_union.1 hp with h | h
  · obtain ⟨⟨v, x, y⟩, _, rfl⟩ := Finset.mem_image.1 h
    exact congrArg List.length (coreVertices_typeOne v [x] [y])
  · obtain ⟨⟨v, x, y⟩, _, rfl⟩ := Finset.mem_image.1 h
    exact congrArg List.length (coreVertices_typeTwo v [x] [y])

theorem output_card_lower (D : TriangleVertex V → TriangleVertex V → Prop)
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (htri : ∀ i j, D (.inl i) (.inl j) ↔ j = successor i) :
    (separatedDemand D).card + (allBaselineSupply D).card + (reservedOutputs D).card +
      (longFreeOutputs D).card + (shortFreeOutputs D).card ≤
    (positivePaths D Finset.univ (trianglePart V) (corePart V)).card := by
  classical
  let A := (separatedDemand D).image List.dropLast
  let B := allBaselineSupply D
  let C := reservedOutputs D
  let E := longFreeOutputs D
  let F := shortFreeOutputs D
  have htri' (v : Fin 3) := (htri v (successor v)).2 rfl
  have hAB : Disjoint A B := separated_baseline_disjoint D
  have hExtra := baseline_separated_extra_disjoint D
  have hC : C ⊆ extraOutputs D := reservedOutputs_extra D htri'
  have hE : E ⊆ extraOutputs D := Finset.filter_subset _ _
  have hF : F ⊆ extraOutputs D := (Finset.sdiff_subset : F ⊆ _).trans (shortOutputs_extra D hOrient htri')
  have hABC : Disjoint (A ∪ B) C := hExtra.mono_right hC
  have hCE : Disjoint C E := by
    rw [Finset.disjoint_left]
    exact fun p h₁ h₂ => (Finset.mem_filter.1 h₂).2.1 h₁
  have hCF : Disjoint C F := by
    rw [Finset.disjoint_left]
    exact fun p h₁ h₂ => (Finset.mem_sdiff.1 h₂).2 h₁
  have hEF : Disjoint E F := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have hlen := shortOutputs_core_length (Finset.mem_sdiff.1 hq).1
    have hlong := (Finset.mem_filter.1 hp).2.2
    omega
  have hABCE : Disjoint (A ∪ B ∪ C) E := Finset.disjoint_union_left.2 ⟨hExtra.mono_right hE, hCE⟩
  have hABCEF : Disjoint (A ∪ B ∪ C ∪ E) F := Finset.disjoint_union_left.2
    ⟨Finset.disjoint_union_left.2 ⟨hExtra.mono_right hF, hCF⟩, hEF⟩
  have hsub : A ∪ B ∪ C ∪ E ∪ F ⊆ positivePaths D Finset.univ (trianglePart V) (corePart V) := by
    have hG : extraOutputs D ⊆ positivePaths D Finset.univ (trianglePart V) (corePart V) :=
      Finset.filter_subset _ _
    exact Finset.union_subset
      (Finset.union_subset (Finset.union_subset (Finset.union_subset (separatedDemand_dropLast_sub D)
        (baseline_supply_sub D htri)) (hC.trans hG)) (hE.trans hG)) (hF.trans hG)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hABCEF, Finset.card_union_of_disjoint hABCE,
    Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB] at h
  have hA : A.card = (separatedDemand D).card := Finset.card_image_of_injOn (separatedDemand_dropLast_inj D)
  rwa [hA] at h

theorem shortOutput_partition (D : TriangleVertex V → TriangleVertex V → Prop) :
    (shortFreeOutputs D).card + (shortReservedOutputs D).card =
      (shortTypeOne D).card + (shortTypeTwo D).card := by
  have h := Finset.card_sdiff_add_card_inter (shortTypeOne D ∪ shortTypeTwo D) (reservedOutputs D)
  rwa [Finset.card_union_of_disjoint (shortType_disjoint D)] at h

end

end ReidProof

/- ShortReserveBound -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem short_reserved_single_core {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) {p : List (TriangleVertex V)}
    (hp : p ∈ shortReservedOutputs D) :
    ∃ x : V, ∃ v : Fin 3, (∀ i, x ∈ coreNeighbors D i ↔ i = v) ∧ extension D [x] v = some p := by
  classical
  obtain ⟨hShort, hRes⟩ := Finset.mem_inter.1 hp
  have hLen := shortOutputs_core_length hShort
  obtain ⟨q, _, v, hv, hd, hE⟩ := mem_reservedOutputs.1 hRes
  have hq : q.length = 1 := by
    rcases extension_shape hE with ⟨d, _, he⟩ | ⟨_, _, d, _, he⟩
    · rw [he, coreVertices_typeTwo, List.length_append, List.length_singleton] at hLen
      omega
    · rw [he, coreVertices_typeOne, List.length_append, List.length_singleton] at hLen
      omega
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hq
  have hStart := mem_firstLabels.1 hv x (by simp)
  obtain ⟨hu, hw⟩ := hd x (by simp)
  refine ⟨x, v, ?_, hE⟩
  intro i
  constructor
  · intro hi
    rcases all_three_labels i v with he | rfl | rfl
    · exact he
    · exact ((hOrient (.inr x) (.inl (predecessor v)) (by simp)).1 hu (Finset.mem_filter.1 hi).2).elim
    · exact ((hOrient (.inr x) (.inl (successor v)) (by simp)).1 hw (Finset.mem_filter.1 hi).2).elim
  · rintro rfl
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hStart⟩

theorem short_reserved_le_band_one (D : TriangleVertex V → TriangleVertex V → Prop)
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) :
    (shortReservedOutputs D).card ≤ (neighborBand (coreNeighbors D) 1).card := by
  classical
  let source := shortReservedOutputs D
  let target := neighborBand (coreNeighbors D) 1
  have hex (p : source) : ∃ x : target, ∃ v : Fin 3,
      (∀ i, x.1 ∈ coreNeighbors D i ↔ i = v) ∧ extension D [x.1] v = some p.1 := by
    obtain ⟨x, v, hOnly, hE⟩ := short_reserved_single_core hOrient p.2
    have hBand : x ∈ target := by
      simp [target, neighborBand, neighborMultiplicity, hOnly, Finset.filter_eq']
    exact ⟨⟨x, hBand⟩, v, hOnly, hE⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro p q he
    obtain ⟨v, hOnly, hp⟩ := hf p
    obtain ⟨w, hOnly', hq⟩ := hf q
    rw [← he] at hOnly' hq
    have hvw := (hOnly' v).1 ((hOnly v).2 rfl)
    subst w
    exact Subtype.ext (Option.some.inj (hp.symm.trans hq))
  simpa only [source, target, Fintype.card_coe] using Fintype.card_le_of_injective f hinj

theorem short_free_with_baseline (D : TriangleVertex V → TriangleVertex V → Prop)
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hdeg : ∀ v, 2 ≤ (coreNeighbors D v).card) :
    15 ≤ (shortFreeOutputs D).card + 2 * (neighborBand (coreNeighbors D) 2).card +
      9 * (neighborBand (coreNeighbors D) 3).card := by
  have h := short_core_supply (coreNeighbors D) hdeg (shortReservedOutputs D).card (short_reserved_le_band_one D hOrient)
  have hSum := congrArg (fun x : ℕ => x) (shortOutput_partition D)
  rw [card_shortTypeOne, card_shortTypeTwo, ← Finset.sum_add_distrib] at hSum
  change (shortFreeOutputs D).card + (shortReservedOutputs D).card =
    ∑ v, let d := coreNeighbors D v \ coreNeighbors D (successor v)
      d.card * (coreNeighbors D (successor v)).card +
        (d.card * (coreNeighbors D (predecessor v)).card - (d ∩ coreNeighbors D (predecessor v)).card) at hSum
  omega

end

end ReidProof

/- OrderTotals -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def orderScore (D : TriangleVertex V → TriangleVertex V → Prop) (c : Cycle V) : ℤ :=
  ∑ v, ∑ q ∈ startsOnOrder D c v, coreScore D q v

private noncomputable def unpaidStarts (D : TriangleVertex V → TriangleVertex V → Prop)
    (c : Cycle V) (v : Fin 3) : Finset (List V) := by
  classical
  exact (startsOnOrder D c v).filter (fun q => hasDeficit D q v ∧ extension D q v = none)

private theorem card_openOnOrder (D : TriangleVertex V → TriangleVertex V → Prop) (c : Cycle V) :
    (openOnOrder D c).card = ∑ v, (unpaidStarts D c v).card := by
  classical
  let e : (Σ _ : List V, Fin 3) ↪ (Σ _ : Fin 3, List V) := ⟨fun p => ⟨p.2, p.1⟩, by
    rintro ⟨q, v⟩ ⟨r, w⟩ he
    have h₁ := congrArg (fun p : Σ _ : Fin 3, List V => p.1) he
    have h₂ := congrArg (fun p : Σ _ : Fin 3, List V => p.2) he
    change v = w at h₁
    change q = r at h₂
    subst w r
    rfl⟩
  have hMap : (openOnOrder D c).map e = Finset.univ.sigma (unpaidStarts D c) := by
    ext ⟨v, q⟩
    rw [Finset.mem_map, Finset.mem_sigma]
    constructor
    · rintro ⟨⟨r, w⟩, h, he⟩
      have h₁ := congrArg (fun p : Σ _ : Fin 3, List V => p.1) he
      have h₂ := congrArg (fun p : Σ _ : Fin 3, List V => p.2) he
      change w = v at h₁
      change r = q at h₂
      subst w r
      obtain ⟨hk, hNo, hc⟩ := Finset.mem_filter.1 h
      obtain ⟨hC, hfirst, hd⟩ := mem_deficitKeys.1 hk
      exact ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨mem_startsOnOrder.2 ⟨hC, hc, hfirst⟩, hd, hNo⟩⟩
    · intro h
      obtain ⟨hstart, hd, hNo⟩ := Finset.mem_filter.1 h.2
      obtain ⟨hq, hc, hv⟩ := mem_startsOnOrder.1 hstart
      exact ⟨⟨q, v⟩, Finset.mem_filter.2 ⟨mem_deficitKeys.2 ⟨hq, hv, hd⟩, hNo, hc⟩, rfl⟩
  rw [← Finset.card_map e, hMap, Finset.card_sigma]

theorem orderScore_ge_open (D : TriangleVertex V → TriangleVertex V → Prop) (c : Cycle V) :
    -((openOnOrder D c).card : ℤ) ≤ orderScore D c := by
  classical
  have h (v : Fin 3) : -((unpaidStarts D c v).card : ℤ) ≤ ∑ q ∈ startsOnOrder D c v, coreScore D q v := by
    rw [unpaidStarts, Finset.natCast_card_filter, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro q hq
    have hqn := (mem_corePaths.1 (mem_startsOnOrder.1 hq).1).2.1
    split
    · exact score_ge_minus_one hqn
    · rename_i hn
      simp only [neg_zero]
      exact score_ge_of_not_open hqn (fun hd hf => hn ⟨hd, hf⟩)
  rw [orderScore, card_openOnOrder, Nat.cast_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum (fun v _ => h v)

private theorem paidStarts_count_sum (D : TriangleVertex V → TriangleVertex V → Prop) (c : Cycle V)
    (v : Fin 3) : ((paidStarts D c v).card : ℤ) = ∑ q ∈ startsOnOrder D c v, (creditAt D q v : ℤ) := by
  classical
  unfold paidStarts
  rw [Finset.natCast_card_filter]
  exact Finset.sum_congr rfl (fun q _ => by unfold creditAt; split <;> rfl)

private theorem orderScore_add_free_closed {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hTri : ∀ v, D (.inl v) (.inl (successor v)))
    (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card) {q : List V} (hn : q.Nodup)
    (hclosed : ∀ e ∈ edgeList q, coreRelation D e.1 e.2) : 0 ≤ orderScore D q + (freeOnOrder D q).card := by
  have h := closed_order_cover hOrient hTri hdeg hn hclosed
  have hz : ((∑ v, ∑ r ∈ startsOnOrder D q v, (demandsAt D r v).card) : ℤ) ≤
      (∑ v, ∑ _ ∈ startsOnOrder D q v, (3 : ℕ)) + (∑ v, (paidStarts D q v).card) + (freeOnOrder D q).card := by
    exact_mod_cast h
  push_cast at hz
  have hEq (v : Fin 3) : (∑ r ∈ startsOnOrder D q v, coreScore D r v) =
      (∑ _ ∈ startsOnOrder D q v, (3 : ℤ)) - (∑ r ∈ startsOnOrder D q v, ((demandsAt D r v).card : ℤ)) +
        (paidStarts D q v).card := by
    simp only [coreScore, Finset.sum_add_distrib, Finset.sum_sub_distrib, paidStarts_count_sum]
  unfold orderScore
  simp only [hEq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  omega

theorem orderScore_add_free {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hTri : ∀ v, D (.inl v) (.inl (successor v)))
    (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card) {q : List V} (hq : q ∈ corePaths D) :
    0 ≤ orderScore D q + (freeOnOrder D q).card := by
  classical
  by_cases hclosed : ∀ e ∈ edgeList q, coreRelation D e.1 e.2
  · exact orderScore_add_free_closed hOrient hTri hdeg (mem_corePaths.1 hq).1 hclosed
  · push Not at hclosed
    obtain ⟨e, he, hm⟩ := hclosed
    have hn := nonclosed_order_cover D hOrient hTri hdeg hq he hm
    have hn' : ((openOnOrder D q).card : ℤ) ≤ (freeOnOrder D q).card := by exact_mod_cast hn
    have hs := orderScore_ge_open D (q : Cycle V)
    omega

noncomputable def allOrders (D : TriangleVertex V → TriangleVertex V → Prop) : Finset (Cycle V) :=
  (corePaths D).image (fun q : List V => (q : Cycle V))

theorem orderScore_sum_filter (D : TriangleVertex V → TriangleVertex V → Prop)
    (P : Cycle V → Prop) [DecidablePred P] :
    (∑ c ∈ (allOrders D).filter P, orderScore D c) =
      ∑ q ∈ (corePaths D).filter (fun q : List V => P (q : Cycle V)), ∑ v ∈ firstLabels D q, coreScore D q v := by
  classical
  let orders := (allOrders D).filter P
  let paths := (corePaths D).filter (fun q : List V => P (q : Cycle V))
  change (∑ c ∈ orders, ∑ v, ∑ q ∈ startsOnOrder D c v, coreScore D q v) =
    ∑ q ∈ paths, ∑ v ∈ firstLabels D q, coreScore D q v
  rw [Finset.sum_comm]
  trans ∑ v : Fin 3, ∑ q ∈ paths.filter (fun q => v ∈ firstLabels D q), coreScore D q v
  · apply Finset.sum_congr rfl
    intro v _
    let available := (corePaths D).filter (fun q => v ∈ firstLabels D q)
    have hStart (c : Cycle V) : startsOnOrder D c v = available.filter (fun q : List V => (q : Cycle V) = c) := by
      ext q
      simp only [mem_startsOnOrder, available, Finset.mem_filter]
      tauto
    have hPaths : (available.filter (fun q : List V => (q : Cycle V) ∈ orders)) =
        paths.filter (fun q => v ∈ firstLabels D q) := by
      ext q
      constructor
      · intro h
        obtain ⟨hq, hv⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 h).1
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hq,
          (Finset.mem_filter.1 (Finset.mem_filter.1 h).2).2⟩, hv⟩
      · intro h
        obtain ⟨hq, hP⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 h).1
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hq, (Finset.mem_filter.1 h).2⟩,
          Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨q, hq, rfl⟩, hP⟩⟩
    simp only [hStart]
    rw [Finset.sum_fiberwise_eq_sum_filter, hPaths]
  · simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_filter]
    have hLabels : Finset.univ.filter (fun v => v ∈ firstLabels D q) = firstLabels D q := by ext v; simp
    rw [hLabels]

end

end ReidProof

/- Crossing -/
namespace ReidProof

def joins {V : Type} (D : V → V → Prop) (p q : List V) : Prop :=
  ∀ x ∈ p.getLast?, ∀ y ∈ q.head?, D x y

noncomputable def crossingPairs {n : ℕ} (D : RelationOn n) (L : Finset (Fin n)) (a b : Fin n) :
    Finset (List (Fin n) × List (Fin n)) := by
  classical
  exact (pathsStarting D Lᶜ b ×ˢ pathsEnding D L a).filter (fun pair => joins D pair.1 pair.2)

@[simp] theorem mem_crossingPairs {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)}
    {a b : Fin n} {p q : List (Fin n)} : (p, q) ∈ crossingPairs D L a b ↔
    p ∈ pathsStarting D Lᶜ b ∧ q ∈ pathsEnding D L a ∧ joins D p q := by
  classical
  simp only [crossingPairs, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem crossingPairs_concat_inj {n : ℕ} (D : RelationOn n) (L : Finset (Fin n))
    (a b : Fin n) : Set.InjOn (fun p : List (Fin n) × List (Fin n) => p.1 ++ p.2)
      (crossingPairs D L a b) := by
  rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' he
  obtain ⟨hp, hq, _⟩ := mem_crossingPairs.1 hpq
  obtain ⟨hp', hq', _⟩ := mem_crossingPairs.1 hpq'
  have hR : ∀ v ∈ p, v ∈ Lᶜ := (mem_pathsStarting.1 hp).2.2.2
  have hR' : ∀ v ∈ p', v ∈ Lᶜ := (mem_pathsStarting.1 hp').2.2.2
  have hL : ∀ v ∈ q, v ∉ Lᶜ := fun v hv => by
    simpa using (mem_pathsEnding.1 hq).2.2.2 v hv
  have hL' : ∀ v ∈ q', v ∉ Lᶜ := fun v hv => by
    simpa using (mem_pathsEnding.1 hq').2.2.2 v hv
  obtain ⟨h₁, h₂⟩ := path_append_recover hR hL hR' hL' he
  exact Prod.ext h₁ h₂

theorem append_crossingPair {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {L : Finset (Fin n)} {a b : Fin n} (ha : a ∈ L) (hb : b ∉ L) (hab : D a b)
    {p q : List (Fin n)} (hpq : (p, q) ∈ crossingPairs D L a b) :
    p ++ q ∈ longPaths (deleteArc D a b) b a := by
  classical
  obtain ⟨hp, hq, hj⟩ := mem_crossingPairs.1 hpq
  obtain ⟨hpn, hpc, hph, hpm⟩ := mem_pathsStarting.1 hp
  obtain ⟨hqn, hqc, hql, hqm⟩ := mem_pathsEnding.1 hq
  have ha' : a ≠ b := fun h => hb (h ▸ ha)
  have hnba : ¬ D b a := (hD.2 a b ha').1 hab
  have hp' : p ≠ [] := by rintro rfl; simp at hph
  have hq' : q ≠ [] := by rintro rfl; simp at hql
  have hpm' : ∀ v ∈ p, v ∉ L := fun v hv => by simpa using hpm v hv
  have hdisjoint : List.Disjoint p q := by
    rw [List.disjoint_left]
    exact fun v h₁ h₂ => hpm' v h₁ (hqm v h₂)
  have hcp : p.IsChain (deleteArc D a b) := hpc.imp_of_mem_imp fun x y hx _ he =>
    ⟨he, fun r => hpm' x hx (r.1 ▸ ha)⟩
  have hcq : q.IsChain (deleteArc D a b) := hqc.imp_of_mem_imp fun x y _ hy he =>
    ⟨he, fun r => hb (r.2 ▸ hqm y hy)⟩
  have hbridge : joins (deleteArc D a b) p q := fun v hv w hw =>
    ⟨hj v hv w hw, fun h => hpm' v (List.mem_of_mem_getLast? hv) (h.1 ▸ ha)⟩
  refine mem_longPaths.2 ⟨List.Nodup.append hpn hqn hdisjoint, hcp.append hcq hbridge,
    (List.head?_append_of_ne_nil _ hp').trans hph,
    (List.getLast?_append_of_ne_nil _ hq').trans hql, ?_⟩
  by_contra! hs
  have hp₂ : p.length = 1 := by
    have hpPos := List.length_pos_iff.2 hp'
    have hqPos := List.length_pos_iff.2 hq'
    simp only [List.length_append] at hs
    omega
  have hq₂ : q.length = 1 := by
    have hqPos := List.length_pos_iff.2 hq'
    simp only [List.length_append] at hs
    omega
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hp₂
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hq₂
  simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hph hql
  subst x y
  exact hnba (hj b (by simp) a (by simp))

theorem crossingPairs_le_destroyed {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {L : Finset (Fin n)} {a b : Fin n} (ha : a ∈ L) (hb : b ∉ L) (hab : D a b) :
    (crossingPairs D L a b).card ≤ (longPaths (deleteArc D a b) b a).card := by
  classical
  have hs : (crossingPairs D L a b).image (fun p => p.1 ++ p.2) ⊆
      longPaths (deleteArc D a b) b a := by
    intro r hr
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.1 hr
    exact append_crossingPair hD ha hb hab hpq
  simpa only [Finset.card_image_of_injOn (crossingPairs_concat_inj D L a b)] using Finset.card_le_card hs

private noncomputable def omittedAt {n : ℕ} (D : RelationOn n) (L : Finset (Fin n)) (a b : Fin n)
    (e : Fin n × Fin n) : Finset (List (Fin n) × List (Fin n)) :=
  pathsIn D Lᶜ b e.2 ×ˢ pathsIn D L e.1 a

theorem crossingPairs_count {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    (L : Finset (Fin n)) (a b : Fin n) :
    (crossingPairs D L a b).card +
      ∑ e ∈ cut D L, (pathsIn D Lᶜ b e.2).card * (pathsIn D L e.1 a).card =
      (pathsStarting D Lᶜ b).card * (pathsEnding D L a).card := by
  classical
  let all := pathsStarting D Lᶜ b ×ˢ pathsEnding D L a
  have he : (cut D L).biUnion (omittedAt D L a b) =
      all.filter (fun p => ¬ joins D p.1 p.2) := by
    ext ⟨p, q⟩
    rw [Finset.mem_biUnion, Finset.mem_filter]
    change (∃ e ∈ cut D L, (p, q) ∈ omittedAt D L a b e) ↔
      (p, q) ∈ pathsStarting D Lᶜ b ×ˢ pathsEnding D L a ∧ ¬ joins D p q
    simp only [omittedAt, Finset.mem_product]
    constructor
    · rintro ⟨⟨y, x⟩, he, hp, hq⟩
      obtain ⟨hy, hx, hd⟩ := mem_cut.1 he
      obtain ⟨⟨hpn, hpc⟩, hph, hpl, hpm⟩ := mem_pathsIn.1 hp
      obtain ⟨⟨hqn, hqc⟩, hqh, hql, hqm⟩ := mem_pathsIn.1 hq
      refine ⟨⟨mem_pathsStarting.2 ⟨hpn, hpc, hph, hpm⟩,
        mem_pathsEnding.2 ⟨hqn, hqc, hql, hqm⟩⟩, ?_⟩
      intro hj
      exact ((hD.2 y x (fun h => hx (h ▸ hy))).1 hd) (hj x (by simp [hpl]) y (by simp [hqh]))
    · rintro ⟨⟨hp, hq⟩, hj⟩
      obtain ⟨hpn, hpc, hph, hpm⟩ := mem_pathsStarting.1 hp
      obtain ⟨hqn, hqc, hql, hqm⟩ := mem_pathsEnding.1 hq
      unfold joins at hj
      push Not at hj
      obtain ⟨x, hx, y, hy, hxy⟩ := hj
      have hx' : x ∉ L := by simpa using hpm x (List.mem_of_mem_getLast? hx)
      have hy' : y ∈ L := hqm y (List.mem_of_mem_head? hy)
      have hxd : p.getLast? = some x := by simpa [eq_comm] using hx
      have hyd : q.head? = some y := by simpa [eq_comm] using hy
      have hyx : D y x := (hD.2 y x (fun h => hx' (h ▸ hy'))).2 hxy
      exact ⟨(y, x), mem_cut.2 ⟨hy', hx', hyx⟩,
        mem_pathsIn.2 ⟨⟨hpn, hpc⟩, hph, hxd, hpm⟩,
        mem_pathsIn.2 ⟨⟨hqn, hqc⟩, hyd, hql, hqm⟩⟩
  have hdisj : (cut D L : Set (Fin n × Fin n)).PairwiseDisjoint (omittedAt D L a b) := by
    rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ hn
    change Disjoint (omittedAt D L a b (x, y)) (omittedAt D L a b (x', y'))
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ h h'
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 h
    obtain ⟨hp', hq'⟩ := Finset.mem_product.1 h'
    have hy := ((mem_pathsIn.1 hp).2.2.1).symm.trans (mem_pathsIn.1 hp').2.2.1
    have hx := ((mem_pathsIn.1 hq).2.1).symm.trans (mem_pathsIn.1 hq').2.1
    exact hn (Prod.ext (Option.some.inj hx) (Option.some.inj hy))
  have hb := Finset.card_biUnion hdisj
  rw [he] at hb
  have hc := Finset.card_filter_add_card_filter_not (s := all) (fun p => joins D p.1 p.2)
  rw [hb] at hc
  simpa only [all, crossingPairs, omittedAt, Finset.card_product] using hc

end ReidProof

/- DestroyedPaths -/
namespace ReidProof

noncomputable def destroyedWithOtherUpStep {n : ℕ} (D : RelationOn n) (L : Finset (Fin n))
    (a b : Fin n) : Finset (List (Fin n)) := by
  classical
  exact (longPaths (deleteArc D a b) b a).filter (fun p => upSteps L p ≠ [])

noncomputable def multiCrossingCycles {n : ℕ} (D : RelationOn n) (L : Finset (Fin n))
    (e : Fin n × Fin n) : Finset (Finset (Fin n × Fin n)) := by
  classical
  exact (cycleFinset D).filter (fun C => e ∈ C ∧ 2 ≤ (C ∩ cut D L).card)

theorem multiCrossingCycles_card_le {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)} {a b : Fin n}
    (hab : D a b) : (multiCrossingCycles D L (a, b)).card ≤ (destroyedWithOtherUpStep D L a b).card := by
  classical
  have hsub : multiCrossingCycles D L (a, b) ⊆ (destroyedWithOtherUpStep D L a b).image edgeSet := by
    intro C hC
    obtain ⟨hc, he, hnum⟩ := Finset.mem_filter.1 hC
    have hm : C ∈ (longPaths (deleteArc D a b) b a).image edgeSet :=
      cycle_with_arc_eq_path_image hab ▸ Finset.mem_filter.2 ⟨hc, he⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
    refine Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, ?_⟩, rfl⟩
    intro hn
    obtain ⟨_, _, hh, hl, _⟩ := mem_longPaths.1 hp
    have hsmall : edgeSet p ∩ cut D L ⊆ {(a, b)} := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨hcycle, hcut⟩ := Finset.mem_inter.1 hxy
      obtain ⟨hx, hy, _⟩ := mem_cut.1 hcut
      rw [mem_edgeSet] at hcycle
      cases p with
      | nil => simp at hh
      | cons z p =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst z
        rw [edgeList_cons, List.mem_append, List.mem_singleton] at hcycle
        rcases hcycle with hcycle | hcycle
        · have hstep : (x, y) ∈ upSteps L (b :: p) := mem_upSteps.2 ⟨hcycle, hx, hy⟩
          rw [hn] at hstep
          simp at hstep
        · have hlast : (b :: p).getLast (by simp) = a := by
            simpa [List.getLast?_eq_some_getLast] using hl
          apply Finset.mem_singleton.2
          rwa [hlast] at hcycle
    have hle := Finset.card_le_card hsmall
    rw [Finset.card_singleton] at hle
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem crossingPairs_chain_stays {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)}
    {a b : Fin n} {p q : List (Fin n)} (hpq : (p, q) ∈ crossingPairs D L a b) :
    (p ++ q).IsChain (fun x y => x ∈ L → y ∈ L) := by
  obtain ⟨hp, hq, _⟩ := mem_crossingPairs.1 hpq
  obtain ⟨_, hpc, _, hpm⟩ := mem_pathsStarting.1 hp
  obtain ⟨_, hqc, _, hqm⟩ := mem_pathsEnding.1 hq
  have hleft : p.IsChain (fun x y => x ∈ L → y ∈ L) := hpc.imp_of_mem_imp (by
    intro x y hx _ _ h
    exact (Finset.mem_compl.1 (hpm x hx) h).elim)
  have hright : q.IsChain (fun x y => x ∈ L → y ∈ L) := hqc.imp_of_mem_imp (by
    intro x y _ hy _ _
    exact hqm y hy)
  exact hleft.append hright (fun _ _ y hy _ => hqm y (List.mem_of_mem_head? hy))

theorem destroyed_card_ge_crossing_plus_multi {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {L : Finset (Fin n)} {a b : Fin n} (hab : (a, b) ∈ cut D L) :
    (crossingPairs D L a b).card + (multiCrossingCycles D L (a, b)).card ≤
      (longPaths (deleteArc D a b) b a).card := by
  classical
  obtain ⟨ha, hb, hDab⟩ := mem_cut.1 hab
  let once := (crossingPairs D L a b).image (fun p => p.1 ++ p.2)
  let more := destroyedWithOtherUpStep D L a b
  have hd : Disjoint once more := by
    rw [Finset.disjoint_left]
    intro p hp hm
    obtain ⟨⟨q, r⟩, hqr, rfl⟩ := Finset.mem_image.1 hp
    exact (Finset.mem_filter.1 hm).2 (upSteps_empty_of_stays (crossingPairs_chain_stays hqr))
  have hsub : once ∪ more ⊆ longPaths (deleteArc D a b) b a := by
    intro p hp
    rcases Finset.mem_union.1 hp with ho | hm
    · obtain ⟨⟨q, r⟩, hqr, rfl⟩ := Finset.mem_image.1 ho
      exact append_crossingPair hD ha hb hDab hqr
    · exact (Finset.mem_filter.1 hm).1
  have hcard : once.card = (crossingPairs D L a b).card :=
    Finset.card_image_of_injOn (crossingPairs_concat_inj D L a b)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hcard] at hle
  exact (Nat.add_le_add_left (multiCrossingCycles_card_le (L := L) hDab) _).trans hle

end ReidProof

/- CreatedPaths -/
namespace ReidProof

noncomputable def createdWithOneUpStep {n : ℕ} (D : RelationOn n) (L : Finset (Fin n))
    (a b : Fin n) : Finset (List (Fin n)) := by
  classical
  exact (longPaths (deleteArc D a b) a b).filter (fun p => (upSteps L p).length = 1)

private noncomputable def oneUpCandidates {n : ℕ} (D : RelationOn n) (L : Finset (Fin n))
    (a b : Fin n) (e : Fin n × Fin n) : Finset (List (Fin n)) := by
  classical
  exact (pathsIn D L a e.1 ×ˢ pathsIn D Lᶜ e.2 b).image (fun pair => pair.1 ++ pair.2)

theorem createdWithOneUpStep_le {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ L) (hb : b ∉ L) : (createdWithOneUpStep D L a b).card ≤
      ∑ e ∈ (cut D L).erase (a, b), (pathsIn D L a e.1).card * (pathsIn D Lᶜ e.2 b).card := by
  classical
  let all := ((cut D L).erase (a, b)).biUnion (oneUpCandidates D L a b)
  have hsub : createdWithOneUpStep D L a b ⊆ all := by
    intro p hp
    obtain ⟨hlp, hone⟩ := Finset.mem_filter.1 hp
    obtain ⟨hn, hc, hh, hl, _⟩ := mem_longPaths.1 hlp
    obtain ⟨e, he⟩ := List.length_eq_one_iff.1 hone
    obtain ⟨l, r, hnl, hnr, rfl, hls, hrs, hbe⟩ := one_upStep_split hh hl ha hb he
    have hcLeft : l.IsChain (deleteArc D a b) := hc.left_of_append
    have hcRight : r.IsChain (deleteArc D a b) := hc.right_of_append
    have hbridge : deleteArc D a b (l.getLast hnl) (r.head hnr) :=
      hc.rel_getLast_head_of_append hnl hnr
    have hlh : l.head? = some a := by rwa [List.head?_append_of_ne_nil _ hnl] at hh
    have hrl : r.getLast? = some b := by rwa [List.getLast?_append_of_ne_nil _ hnr] at hl
    have hpIn : l ∈ pathsIn D L a (l.getLast hnl) := mem_pathsIn.2 ⟨
      ⟨(List.nodup_append'.1 hn).1, hcLeft.imp (fun _ _ h => h.1)⟩, hlh,
      List.getLast?_eq_some_getLast hnl, hls⟩
    have hqIn : r ∈ pathsIn D Lᶜ (r.head hnr) b := mem_pathsIn.2 ⟨
      ⟨(List.nodup_append'.1 hn).2.1, hcRight.imp (fun _ _ h => h.1)⟩,
      List.head?_eq_some_head hnr, hrl, fun x hm => Finset.mem_compl.2 (hrs x hm)⟩
    have hbIn : (l.getLast hnl, r.head hnr) ∈ (cut D L).erase (a, b) :=
      Finset.mem_erase.2 ⟨fun hf => hbridge.2 (Prod.mk.inj hf),
        mem_cut.2 ⟨hls _ (List.getLast_mem hnl), hrs _ (List.head_mem hnr), hbridge.1⟩⟩
    exact Finset.mem_biUnion.2 ⟨(l.getLast hnl, r.head hnr), hbIn,
      Finset.mem_image.2 ⟨(l, r), Finset.mem_product.2 ⟨hpIn, hqIn⟩, rfl⟩⟩
  calc
    (createdWithOneUpStep D L a b).card ≤ all.card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ (cut D L).erase (a, b), (oneUpCandidates D L a b e).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun e _ => by
      unfold oneUpCandidates
      exact Finset.card_image_le.trans_eq (Finset.card_product _ _)

noncomputable def createdWithTwoUpSteps {n : ℕ} (D : RelationOn n) (L : Finset (Fin n))
    (a b : Fin n) : Finset (List (Fin n)) := by
  classical
  exact (longPaths (deleteArc D a b) a b).filter (fun p => (upSteps L p).length = 2)

theorem upSteps_subset_remaining {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)} {a b : Fin n}
    {p : List (Fin n)} (hp : p.IsChain (deleteArc D a b)) :
    (upSteps L p).toFinset ⊆ (cut D L).erase (a, b) := by
  classical
  intro e he
  obtain ⟨hst, heL, heR⟩ := mem_upSteps.1 (List.mem_toFinset.1 he)
  have hd := (isChain_iff_steps _ _).1 hp e hst
  rcases e with ⟨x, y⟩
  exact Finset.mem_erase.2 ⟨fun h => hd.2 (Prod.mk.inj h), mem_cut.2 ⟨heL, heR, hd.1⟩⟩

theorem created_two_uses_remaining {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)} {a b : Fin n}
    (hab : (a, b) ∈ cut D L) (hcard : (cut D L).card = 3)
    {p : List (Fin n)} (hp : p ∈ createdWithTwoUpSteps D L a b) :
    (upSteps L p).toFinset = (cut D L).erase (a, b) := by
  classical
  obtain ⟨hl, htwo⟩ := Finset.mem_filter.1 hp
  obtain ⟨hn, hc, _, _, _⟩ := mem_longPaths.1 hl
  have hNd : (upSteps L p).Nodup := (steps_nodup hn).filter _
  have hs := upSteps_subset_remaining (L := L) hc
  apply Finset.eq_of_subset_of_card_le hs
  rw [Finset.card_erase_of_mem hab, hcard, List.toFinset_card_of_nodup hNd, htwo]

theorem created_card_split {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)} {a b : Fin n}
    (hab : (a, b) ∈ cut D L) (hcard : (cut D L).card = 3) :
    (longPaths (deleteArc D a b) a b).card = (createdWithOneUpStep D L a b).card +
      (createdWithTwoUpSteps D L a b).card := by
  classical
  obtain ⟨ha, hb, _⟩ := mem_cut.1 hab
  have hdisj : Disjoint (createdWithOneUpStep D L a b) (createdWithTwoUpSteps D L a b) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h₁ := (Finset.mem_filter.1 hp).2
    have h₂ := (Finset.mem_filter.1 hq).2
    omega
  have hu : longPaths (deleteArc D a b) a b =
      createdWithOneUpStep D L a b ∪ createdWithTwoUpSteps D L a b := by
    ext p
    simp only [Finset.mem_union, createdWithOneUpStep, createdWithTwoUpSteps, Finset.mem_filter]
    constructor
    · intro h
      obtain ⟨hn, hc, hh, hl, _⟩ := mem_longPaths.1 h
      have hNd : (upSteps L p).Nodup := (steps_nodup hn).filter _
      have hle := Finset.card_le_card (upSteps_subset_remaining (L := L) hc)
      rw [Finset.card_erase_of_mem hab, hcard, List.toFinset_card_of_nodup hNd] at hle
      have hpos : 0 < (upSteps L p).length := by
        by_contra! hm
        have he : upSteps L p = [] := List.length_eq_zero_iff.1 (by omega)
        have hstay := chain_starts_in hh ha (chain_no_exit L p he)
        exact hb (hstay b (List.mem_of_mem_getLast? (by simp [hl])))
      have hor : (upSteps L p).length = 1 ∨ (upSteps L p).length = 2 := by omega
      exact hor.elim (fun h₁ => Or.inl ⟨h, h₁⟩) (fun h₂ => Or.inr ⟨h, h₂⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [hu, Finset.card_union_of_disjoint hdisj]

theorem createdTwo_empty_with_shared_tail {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)}
    {a b x y z : Fin n} (hab : (a, b) ∈ cut D L) (hcard : (cut D L).card = 3)
    (hy : (x, y) ∈ (cut D L).erase (a, b)) (hz : (x, z) ∈ (cut D L).erase (a, b))
    (hyz : y ≠ z) : createdWithTwoUpSteps D L a b = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro p hp
  have he := created_two_uses_remaining hab hcard hp
  rw [← he, List.mem_toFinset, mem_upSteps] at hy hz
  exact hyz (steps_unique_next (mem_longPaths.1 (Finset.mem_filter.1 hp).1).1 hy.1 hz.1)

theorem createdTwo_empty_with_shared_head {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)}
    {a b x y z : Fin n} (hab : (a, b) ∈ cut D L) (hcard : (cut D L).card = 3)
    (hy : (y, x) ∈ (cut D L).erase (a, b)) (hz : (z, x) ∈ (cut D L).erase (a, b))
    (hyz : y ≠ z) : createdWithTwoUpSteps D L a b = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro p hp
  have he := created_two_uses_remaining hab hcard hp
  rw [← he, List.mem_toFinset, mem_upSteps] at hy hz
  exact hyz (steps_unique_prev (mem_longPaths.1 (Finset.mem_filter.1 hp).1).1 hy.1 hz.1)

end ReidProof

/- OneCrossingBalance -/
namespace ReidProof

open OMA.S_reid_conjecture_adam_three_arc_connected_tournaments

noncomputable def crossingWeight {n : ℕ} (D : RelationOn n) (L : Finset (Fin n))
    (e f : Fin n × Fin n) : ℕ :=
  (pathsIn D Lᶜ e.2 f.2).card * (pathsIn D L f.1 e.1).card

private theorem crossingWeight_diag {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)}
    {e : Fin n × Fin n} (he : e ∈ cut D L) : crossingWeight D L e e = 1 := by
  rcases e with ⟨a, b⟩
  obtain ⟨ha, hb, _⟩ := mem_cut.1 he
  simp [crossingWeight, pathsIn_same ha, pathsIn_same (Finset.mem_compl.2 hb)]

private theorem card_two_le_of_mem {α : Type} {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : 2 ≤ s.card := by
  by_contra! h
  exact hxy (Finset.card_le_one.1 (by omega) x hx y hy)

theorem tail_degree_two {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)}
    (hconn : IsArcConnected D 3) (hc : (cut D L).card = 3)
    {e f : Fin n × Fin n} (he : e ∈ cut D L) (hf : f ∈ cut D L) (hef : e ≠ f)
    (ht : e.1 = f.1) (hL : (L.erase e.1).Nonempty) : 2 ≤ (inSide D L e.1).card := by
  have b₁ : e ∈ cutTails D L e.1 := by cases e; exact mem_cutTails.2 ⟨he, rfl⟩
  have b₂ : f ∈ cutTails D L e.1 := by cases f; exact mem_cutTails.2 ⟨hf, ht.symm⟩
  have ha : e.1 ∈ L := by cases e; exact (mem_cut.1 he).1
  exact (card_two_le_of_mem b₁ b₂ hef).trans (min_cut_tail_degree hconn hc ha hL)

theorem head_degree_two {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)}
    (hconn : IsArcConnected D 3) (hc : (cut D L).card = 3)
    {e f : Fin n × Fin n} (he : e ∈ cut D L) (hf : f ∈ cut D L) (hef : e ≠ f)
    (ht : e.2 = f.2) (hR : (Lᶜ.erase e.2).Nonempty) : 2 ≤ (outSide D Lᶜ e.2).card := by
  have b₁ : e ∈ cutHeads D L e.2 := by cases e; exact mem_cutHeads.2 ⟨he, rfl⟩
  have b₂ : f ∈ cutHeads D L e.2 := by cases f; exact mem_cutHeads.2 ⟨hf, ht.symm⟩
  have hb : e.2 ∉ L := by cases e; exact (mem_cut.1 he).2.1
  exact (card_two_le_of_mem b₁ b₂ hef).trans (min_cut_head_degree hconn hc hb hR)

private theorem two_starts_spare {n : ℕ} {D : RelationOn n} {S : Finset (Fin n)}
    {x y z : Fin n} (hy : y ∈ S) (h : x ≠ z ∨ x = y)
    (hdegX : x = y → 2 ≤ (inSide D S y).card)
    (hdegZ : z = y → 2 ≤ (inSide D S y).card) :
    (pathsIn D S x y).card + (pathsIn D S z y).card + 1 ≤ (pathsEnding D S y).card := by
  by_cases hxy : x = y
  · by_cases hzy : z = y
    · subst x z
      have hm := pathsEnding_ge_inSide (D := D) hy
      rw [pathsIn_same hy, Finset.card_singleton]
      have hd := hdegX rfl
      omega
    · subst x
      simpa only [Nat.add_comm (pathsIn D S y y).card] using
        pathsEnding_spare_predecessor hy hzy (hdegX rfl)
  · have hxz := h.resolve_right hxy
    by_cases hzy : z = y
    · subst z
      exact pathsEnding_spare_predecessor hy hxy (hdegZ rfl)
    · exact pathsEnding_spare_singleton hy hxz (Ne.symm hxy) (Ne.symm hzy)

private theorem cut_one_crossing_margin {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)}
    (hconn : IsArcConnected D 3) (hc : (cut D L).card = 3)
    {e : Fin n × Fin n} (he : e ∈ cut D L)
    (hL : (L.erase e.1).Nonempty) (hR : (Lᶜ.erase e.2).Nonempty) :
    2 * (∑ f ∈ (cut D L).erase e, crossingWeight D L e f) + 2 ≤
      (pathsStarting D Lᶜ e.2).card * (pathsEnding D L e.1).card := by
  classical
  have hc₂ : ((cut D L).erase e).card = 2 := by rw [Finset.card_erase_of_mem he, hc]
  obtain ⟨f, g, hfg, hset⟩ := Finset.card_eq_two.1 hc₂
  have hf' : f ∈ (cut D L).erase e := by simp [hset]
  have hg' : g ∈ (cut D L).erase e := by simp [hset]
  obtain ⟨hfe, hf⟩ := Finset.mem_erase.1 hf'
  obtain ⟨hge, hg⟩ := Finset.mem_erase.1 hg'
  have ha : e.1 ∈ L := by cases e; exact (mem_cut.1 he).1
  have hb : e.2 ∈ Lᶜ := by cases e; exact Finset.mem_compl.2 (mem_cut.1 he).2.1
  have hleft : 2 ≤ (pathsEnding D L e.1).card := by
    have hd := min_cut_tail_degree hconn hc ha hL
    have hle := pathsEnding_ge_inSide (D := D) ha
    have hpos : 0 < (cutTails D L e.1).card :=
      Finset.card_pos.2 ⟨e, by cases e; exact mem_cutTails.2 ⟨he, rfl⟩⟩
    omega
  have hright : 2 ≤ (pathsStarting D Lᶜ e.2).card := by
    have hd := min_cut_head_degree hconn hc (Finset.mem_compl.1 hb) hR
    have hle := pathsStarting_ge_outSide (D := D) hb
    have hpos : 0 < (cutHeads D L e.2).card :=
      Finset.card_pos.2 ⟨e, by cases e; exact mem_cutHeads.2 ⟨he, rfl⟩⟩
    omega
  have hspare :
      (pathsIn D L f.1 e.1).card + (pathsIn D L g.1 e.1).card + 1 ≤ (pathsEnding D L e.1).card ∨
      (pathsIn D Lᶜ e.2 f.2).card + (pathsIn D Lᶜ e.2 g.2).card + 1 ≤
        (pathsStarting D Lᶜ e.2).card := by
    by_cases hl : f.1 ≠ g.1 ∨ f.1 = e.1
    · exact Or.inl (two_starts_spare ha hl
        (fun h => tail_degree_two hconn hc he hf (Ne.symm hfe) h.symm hL)
        (fun h => tail_degree_two hconn hc he hg (Ne.symm hge) h.symm hL))
    · have hfst : f.1 = g.1 := by by_contra h; exact hl (Or.inl h)
      have hsnd : f.2 ≠ g.2 := fun h => hfg (Prod.ext hfst h)
      have hd : inSide (transpose D) Lᶜ e.2 = outSide D Lᶜ e.2 := by
        ext v
        simp [transpose]
      have hh := two_starts_spare (D := transpose D) (x := f.2) (z := g.2) hb (Or.inl hsnd)
        (fun h => by rw [hd]; exact head_degree_two hconn hc he hf (Ne.symm hfe) h.symm hR)
        (fun h => by rw [hd]; exact head_degree_two hconn hc he hg (Ne.symm hge) h.symm hR)
      right
      simpa only [pathsStarting, Finset.card_image_of_injective _ List.reverse_injective,
        card_pathsIn_transpose] using hh
  have h := offDiagonal_balance _ _ _ _ _ _ hright hleft
    (pathsIn_last_le_half (y := f.2) hb hright) (pathsIn_last_le_half (y := g.2) hb hright)
    (pathsIn_first_le_half (x := f.1) ha hleft) (pathsIn_first_le_half (x := g.1) ha hleft)
    (hspare.symm)
  simpa [hset, crossingWeight, hfg] using h

private theorem crossing_sum_swap {V : Type} [DecidableEq V] (s : Finset V) (W : V → V → ℕ) :
    (∑ e ∈ s, ∑ f ∈ s.erase e, W e f) = ∑ e ∈ s, ∑ f ∈ s.erase e, W f e := by
  have he (e : V) : s.erase e = s.filter (fun f => f ≠ e) := by
    ext f
    simp [and_comm]
  simp only [he, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => ?_))
  by_cases h : e = f
  · simp [h]
  · simp [h, Ne.symm h]

theorem cut_one_crossing_total {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {L : Finset (Fin n)} (hconn : IsArcConnected D 3) (hc : (cut D L).card = 3)
    (hL : ∀ e ∈ cut D L, (L.erase e.1).Nonempty)
    (hR : ∀ e ∈ cut D L, (Lᶜ.erase e.2).Nonempty) :
    (∑ e ∈ cut D L, (createdWithOneUpStep D L e.1 e.2).card) <
      ∑ e ∈ cut D L, (crossingPairs D L e.1 e.2).card := by
  classical
  let W := crossingWeight D L
  let new := fun e : Fin n × Fin n => (createdWithOneUpStep D L e.1 e.2).card
  let old := fun e : Fin n × Fin n => (crossingPairs D L e.1 e.2).card
  have margin (e : Fin n × Fin n) (he : e ∈ cut D L) :
      (∑ f ∈ (cut D L).erase e, W e f) + 1 ≤ old e := by
    have hh := cut_one_crossing_margin hconn hc he (hL e he) (hR e he)
    have hsum : old e + ∑ f ∈ cut D L, W e f =
        (pathsStarting D Lᶜ e.2).card * (pathsEnding D L e.1).card := crossingPairs_count hD L e.1 e.2
    have her := Finset.sum_erase_add (s := cut D L) (W e) he
    have hdiag : W e e = 1 := crossingWeight_diag he
    change 2 * (∑ f ∈ (cut D L).erase e, W e f) + 2 ≤ _ at hh
    omega
  have hcreated (e : Fin n × Fin n) (he : e ∈ cut D L) :
      new e ≤ ∑ f ∈ (cut D L).erase e, W f e := by
    rcases e with ⟨a, b⟩
    have ⟨ha, hb, _⟩ := mem_cut.1 he
    simpa [new, W, crossingWeight, Nat.mul_comm] using createdWithOneUpStep_le (D := D) ha hb
  have hs₁ := Finset.sum_le_sum hcreated
  have hs₂ := Finset.sum_le_sum margin
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc, Nat.mul_one] at hs₂
  rw [crossing_sum_swap] at hs₂
  change (∑ e ∈ cut D L, new e) < ∑ e ∈ cut D L, old e
  omega

end ReidProof

/- TwoCrossing -/
namespace ReidProof

open OMA.S_reid_conjecture_adam_three_arc_connected_tournaments

private theorem edgeSet_inter_cut_of_wrap_down {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)}
    {q : List (Fin n)} (hq : q ≠ []) (hc : q.IsChain D) (hout : q.getLast hq ∉ L) :
    edgeSet q ∩ cut D L = (upSteps L q).toFinset := by
  classical
  cases q with
  | nil => exact (hq rfl).elim
  | cons x t =>
    ext ⟨a, b⟩
    simp only [Finset.mem_inter, List.mem_toFinset, mem_upSteps, mem_edgeSet, edgeList_cons,
      List.mem_append, List.mem_singleton, mem_cut]
    constructor
    · rintro ⟨h, ha, hb, _⟩
      rcases h with h | h
      · exact ⟨h, ha, hb⟩
      · have h' : a = (x :: t).getLast hq := congrArg Prod.fst h
        exact (hout (h' ▸ ha)).elim
    · rintro ⟨h, ha, hb⟩
      exact ⟨Or.inl h, ha, hb, (isChain_iff_steps _ _).1 hc _ h⟩

theorem trim_last_of_two_upSteps {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {L : Finset (Fin n)} {a b : Fin n} (hab : (a, b) ∈ cut D L) (hcard : (cut D L).card = 3)
    (hsafe : ∀ e ∈ (cut D L).erase (a, b), e.2 ≠ b)
    {p : List (Fin n)} (hp : p ∈ createdWithTwoUpSteps D L a b) :
    edgeSet p.dropLast ∈ cycleFinset D ∧
      edgeSet p.dropLast ∩ cut D L = (cut D L).erase (a, b) ∧ p.dropLast.head? = some a := by
  classical
  have hUses := created_two_uses_remaining hab hcard hp
  obtain ⟨hp, htwo⟩ := Finset.mem_filter.1 hp
  obtain ⟨hn, hc, hh, hl, hlen⟩ := mem_longPaths.1 hp
  obtain ⟨ha, _, _⟩ := mem_cut.1 hab
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.1 hl
  have hnq : q ≠ [] := by rintro rfl; simp at hlen
  have hhd : q.head? = some a := (List.head?_append_of_ne_nil _ hnq).symm.trans hh
  have hql : (q ++ [b]).dropLast = q := by simp
  rw [hql]
  let c := q.getLast hnq
  have hcb : deleteArc D a b c b := hc.rel_getLast_head_of_append hnq (by simp)
  have hcR : c ∉ L := by
    intro hm
    have he : (c, b) ∈ (cut D L).erase (a, b) := Finset.mem_erase.2
      ⟨fun h => hcb.2 (Prod.mk.inj h), mem_cut.2 ⟨hm, (mem_cut.1 hab).2.1, hcb.1⟩⟩
    exact hsafe _ he rfl
  have hsame : upSteps L (q ++ [b]) = upSteps L q := by
    rw [upSteps, steps_append q [b] hnq (by simp)]
    simp [upSteps, steps, c, hcR]
  rw [hsame] at hUses htwo
  have hqLen : 3 ≤ q.length := by
    have hle : (upSteps L q).length ≤ (steps q).length := List.length_filter_le _ _
    rw [htwo, steps_length] at hle
    omega
  have hnq' := (List.nodup_append'.1 hn).1
  have hca : D c a := by
    have hne : a ≠ c := fun h => hcR (h ▸ ha)
    refine (hD.2 c a hne.symm).2 (fun hac => ?_)
    have hne' : c ≠ b := fun h => ((List.nodup_append'.1 hn).2.2)
      (List.getLast_mem hnq) (by simp [c, h])
    have he : (a, c) ∈ (cut D L).erase (a, b) :=
      Finset.mem_erase.2 ⟨fun h => hne' (congrArg Prod.snd h), mem_cut.2 ⟨ha, hcR, hac⟩⟩
    rw [← hUses] at he
    have hst := (mem_upSteps.1 (List.mem_toFinset.1 he)).1
    have hlen' := length_eq_two_of_endpoint_step hnq' hhd (List.getLast?_eq_some_getLast hnq) hst
    omega
  have hchain : q.IsChain D := hc.left_of_append.imp (fun _ _ h => h.1)
  refine ⟨mem_cycleFinset.2 ⟨q, hnq', hqLen, ?_, ?_⟩,
    (edgeSet_inter_cut_of_wrap_down hnq hchain hcR).trans hUses, hhd⟩
  · cases q with
    | nil => exact (hnq rfl).elim
    | cons x q =>
      have hx : x = a := by simpa using hhd
      subst x
      intro e he
      change e ∈ edgeList (a :: q) at he
      rw [edgeList_cons, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact (isChain_iff_steps _ _).1 hchain _ he
      · exact hca
  · ext e
    rw [mem_edgeSet]
    simp [edgeList]

theorem trim_first_of_two_upSteps {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {L : Finset (Fin n)} {a b : Fin n} (hab : (a, b) ∈ cut D L) (hcard : (cut D L).card = 3)
    (hsafe : ∀ e ∈ (cut D L).erase (a, b), e.1 ≠ a)
    {p : List (Fin n)} (hp : p ∈ createdWithTwoUpSteps D L a b) :
    edgeSet p.tail ∈ cycleFinset D ∧
      edgeSet p.tail ∩ cut D L = (cut D L).erase (a, b) ∧ p.tail.getLast? = some b := by
  classical
  have hba : (b, a) ∈ cut (transpose D) Lᶜ := by
    simpa [transpose_cut] using hab
  have hcard' : (cut (transpose D) Lᶜ).card = 3 := (card_transpose_cut D L).trans hcard
  have hs : ∀ e ∈ (cut (transpose D) Lᶜ).erase (b, a), e.2 ≠ a := by
    intro e he
    rcases e with ⟨x, y⟩
    obtain ⟨hne, hm⟩ := Finset.mem_erase.1 he
    have hswap : (y, x) ∈ cut D L := by simpa [transpose_cut] using hm
    exact hsafe (y, x) (Finset.mem_erase.2 ⟨fun he => hne (congrArg Prod.swap he), hswap⟩)
  have hpr : p.reverse ∈ createdWithTwoUpSteps (transpose D) Lᶜ b a := by
    obtain ⟨hpath, htwo⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · simpa only [transpose_deleteArc] using longPaths_reverse_transpose hpath
    · simpa only [upSteps_reverse_compl, List.length_map, List.length_reverse] using htwo
  obtain ⟨hc, he, hh⟩ := trim_last_of_two_upSteps (transpose_tournament hD) hba hcard' hs hpr
  rw [List.dropLast_reverse, edgeSet_reverse] at hc he
  refine ⟨?_, ?_, by simpa only [List.dropLast_reverse, List.head?_reverse] using hh⟩
  · have hs' := swap_mem_transpose hc
    rw [swapEdges_involution (edgeSet p.tail)] at hs'
    exact hs'
  · ext ⟨x, y⟩
    have hms := Finset.ext_iff.1 he (y, x)
    simpa [transpose_cut, Finset.mem_erase, Prod.mk.injEq, and_comm] using hms

end ReidProof

/- NonexceptionalCut -/
namespace ReidProof

open OMA.S_reid_conjecture_adam_three_arc_connected_tournaments

def headUnused {n : ℕ} (D : RelationOn n) (L : Finset (Fin n)) (e : Fin n × Fin n) : Prop :=
  ∀ f ∈ (cut D L).erase e, f.2 ≠ e.2

def tailUnused {n : ℕ} (D : RelationOn n) (L : Finset (Fin n)) (e : Fin n × Fin n) : Prop :=
  ∀ f ∈ (cut D L).erase e, f.1 ≠ e.1

private theorem createdTwo_le_multiCrossing {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {L : Finset (Fin n)} (hcard : (cut D L).card = 3)
    (hsafe : ∀ e ∈ cut D L, headUnused D L e ∨ tailUnused D L e) :
    (∑ e ∈ cut D L, (createdWithTwoUpSteps D L e.1 e.2).card) ≤
      ∑ e ∈ cut D L, (multiCrossingCycles D L e).card := by
  classical
  let source := (cut D L).sigma (fun e => createdWithTwoUpSteps D L e.1 e.2)
  let target := (cut D L).sigma (multiCrossingCycles D L)
  have hpick : ∀ e : Fin n × Fin n, ∃ f, f ∈ (cut D L).erase e := by
    intro e
    apply Finset.card_pos.1
    by_cases he : e ∈ cut D L
    · simp [Finset.card_erase_of_mem he, hcard]
    · simp [Finset.erase_eq_of_notMem he, hcard]
  choose port hport using hpick
  let trim := fun (e : Fin n × Fin n) (p : List (Fin n)) =>
    if headUnused D L e then p.dropLast else p.tail
  let send := fun (x : Σ _ : Fin n × Fin n, List (Fin n)) =>
    (⟨port x.1, edgeSet (trim x.1 x.2)⟩ : Σ _ : Fin n × Fin n, Finset (Fin n × Fin n))
  have hdata (e : Fin n × Fin n) (he : e ∈ cut D L) {p : List (Fin n)}
      (hp : p ∈ createdWithTwoUpSteps D L e.1 e.2) : edgeSet (trim e p) ∈ cycleFinset D ∧
        edgeSet (trim e p) ∩ cut D L = (cut D L).erase e := by
    rcases e with ⟨a, b⟩
    by_cases hh : headUnused D L (a, b)
    · have h := trim_last_of_two_upSteps hD he hcard hh hp
      simpa only [trim, if_pos hh] using ⟨h.1, h.2.1⟩
    · have h := trim_first_of_two_upSteps hD he hcard ((hsafe _ he).resolve_left hh) hp
      simpa only [trim, if_neg hh] using ⟨h.1, h.2.1⟩
  have maps : Set.MapsTo send (↑source) (↑target) := by
    rintro ⟨e, p⟩ h
    obtain ⟨he, hp⟩ := Finset.mem_sigma.1 h
    obtain ⟨hc, hi⟩ := hdata e he hp
    have he' : port e ∈ cut D L := (Finset.mem_erase.1 (hport e)).2
    have hm : port e ∈ edgeSet (trim e p) ∩ cut D L := hi.symm ▸ hport e
    have hnum : 2 ≤ (edgeSet (trim e p) ∩ cut D L).card := by
      rw [hi, Finset.card_erase_of_mem he, hcard]
    exact Finset.mem_sigma.2 ⟨he', Finset.mem_filter.2 ⟨hc, (Finset.mem_inter.1 hm).1, hnum⟩⟩
  have inj : Set.InjOn send (↑source) := by
    rintro ⟨e, p⟩ he ⟨f, q⟩ hf heq
    obtain ⟨he', hp⟩ := Finset.mem_sigma.1 he
    obtain ⟨hf', hq⟩ := Finset.mem_sigma.1 hf
    have hEq := congrArg (fun c : Σ _ : Fin n × Fin n, Finset (Fin n × Fin n) => c.2) heq
    change edgeSet (trim e p) = edgeSet (trim f q) at hEq
    have hCut := (hdata e he' hp).2.symm.trans
      ((congrArg (· ∩ cut D L) hEq).trans (hdata f hf' hq).2)
    have hef : e = f := by
      by_contra hn
      have hh : e ∈ (cut D L).erase f := Finset.mem_erase.2 ⟨hn, he'⟩
      exact (Finset.notMem_erase e (cut D L)) (hCut.symm ▸ hh)
    subst f
    apply congrArg (Sigma.mk e)
    have ⟨np, _, php, hpl, _⟩ := mem_longPaths.1 (Finset.mem_filter.1 hp).1
    have ⟨nq, _, qhp, hql, _⟩ := mem_longPaths.1 (Finset.mem_filter.1 hq).1
    rcases e with ⟨a, b⟩
    by_cases hh : headUnused D L (a, b)
    · simp only [trim, if_pos hh] at hEq
      have hph := (trim_last_of_two_upSteps hD he' hcard hh hp).2.2
      have hqh := (trim_last_of_two_upSteps hD he' hcard hh hq).2.2
      have hsame := edgeSet_inj_of_head (np.sublist (List.dropLast_sublist _))
        (nq.sublist (List.dropLast_sublist _)) hph hqh hEq
      change p.getLast? = some b at hpl
      change q.getLast? = some b at hql
      change p.dropLast = q.dropLast at hsame
      obtain ⟨P, rfl⟩ := List.getLast?_eq_some_iff.1 hpl
      obtain ⟨Q, rfl⟩ := List.getLast?_eq_some_iff.1 hql
      congr 1
      simpa using hsame
    · simp only [trim, if_neg hh] at hEq
      have ht := (hsafe _ he').resolve_left hh
      have hpl' := (trim_first_of_two_upSteps hD he' hcard ht hp).2.2
      have hql' := (trim_first_of_two_upSteps hD he' hcard ht hq).2.2
      have hrev : edgeSet p.tail.reverse = edgeSet q.tail.reverse := by
        rw [edgeSet_reverse, edgeSet_reverse, hEq]
      have hsame := List.reverse_injective (edgeSet_inj_of_head (List.nodup_reverse.2 np.tail)
        (List.nodup_reverse.2 nq.tail) (List.head?_reverse.trans hpl') (List.head?_reverse.trans hql') hrev)
      cases p with
      | nil => simp at php
      | cons x p =>
        cases q with
        | nil => simp at qhp
        | cons y q =>
          simp only [List.head?_cons, Option.some.injEq] at php qhp
          subst x y
          exact congrArg (a :: ·) hsame
  simpa only [source, target, Finset.card_sigma] using Finset.card_le_card_of_injOn send maps inj

theorem nonexceptional_cut_improves {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {L : Finset (Fin n)} (hconn : IsArcConnected D 3) (hcard : (cut D L).card = 3)
    (hL : ∀ e ∈ cut D L, (L.erase e.1).Nonempty)
    (hR : ∀ e ∈ cut D L, (Lᶜ.erase e.2).Nonempty)
    (hsafe : ∀ e ∈ cut D L, headUnused D L e ∨ tailUnused D L e) :
    ∃ a b, D a b ∧ (cycles (reverse D a b)).ncard < (cycles D).ncard := by
  have hc₁ := cut_one_crossing_total hD hconn hcard hL hR
  have hc₂ := createdTwo_le_multiCrossing hD hcard hsafe
  have hdest : (∑ e ∈ cut D L, (crossingPairs D L e.1 e.2).card) +
      (∑ e ∈ cut D L, (multiCrossingCycles D L e).card) ≤
      ∑ e ∈ cut D L, (longPaths (deleteArc D e.1 e.2) e.2 e.1).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (by
      rintro ⟨a, b⟩ hab
      exact destroyed_card_ge_crossing_plus_multi hD hab)
  have hcreated : (∑ e ∈ cut D L, (longPaths (deleteArc D e.1 e.2) e.1 e.2).card) =
      (∑ e ∈ cut D L, (createdWithOneUpStep D L e.1 e.2).card) +
      (∑ e ∈ cut D L, (createdWithTwoUpSteps D L e.1 e.2).card) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hab
    exact created_card_split hab hcard
  by_contra! hn
  have hle : (∑ e ∈ cut D L, (longPaths (deleteArc D e.1 e.2) e.2 e.1).card) ≤
      ∑ e ∈ cut D L, (longPaths (deleteArc D e.1 e.2) e.1 e.2).card := by
    apply Finset.sum_le_sum
    rintro ⟨a, b⟩ hab
    have ha := (mem_cut.1 hab).2.2
    exact Nat.le_of_not_gt (fun hf => not_lt_of_ge (hn a b ha) ((reverse_decreases_iff hD ha).2 hf))
  omega

end ReidProof

/- ExceptionalCut -/
namespace ReidProof

open OMA.S_reid_conjecture_adam_three_arc_connected_tournaments

theorem cut_shape_of_used_head_and_tail {n : ℕ} {D : RelationOn n} {L : Finset (Fin n)}
    (hcard : (cut D L).card = 3) {e : Fin n × Fin n} (he : e ∈ cut D L)
    (hh : ¬ headUnused D L e) (ht : ¬ tailUnused D L e) :
    ∃ a b x y : Fin n, a ≠ b ∧ x ≠ y ∧ cut D L = {(a, x), (b, x), (b, y)} := by
  classical
  rcases e with ⟨b, x⟩
  unfold headUnused at hh
  unfold tailUnused at ht
  push Not at hh ht
  obtain ⟨⟨a, u⟩, hau, hux⟩ := hh
  obtain ⟨⟨v, y⟩, hvy, hvb⟩ := ht
  change u = x at hux
  change v = b at hvb
  subst u v
  obtain ⟨han, ham⟩ := Finset.mem_erase.1 hau
  obtain ⟨hyn, hym⟩ := Finset.mem_erase.1 hvy
  have hab : a ≠ b := fun h => han (Prod.ext h rfl)
  have hxy : x ≠ y := fun h => hyn (Prod.ext rfl h.symm)
  refine ⟨a, b, x, y, hab, hxy, ?_⟩
  have hsub : ({(a, x), (b, x), (b, y)} : Finset (Fin n × Fin n)) ⊆ cut D L := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact ham
    · exact he
    · exact hym
  have htri : ({(a, x), (b, x), (b, y)} : Finset (Fin n × Fin n)).card = 3 :=
    Finset.card_eq_three.2 ⟨(a, x), (b, x), (b, y), han, (fun h => hab (congrArg Prod.fst h)), hyn.symm, rfl⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, htri])).symm

private theorem counts_at_port {n k : ℕ} {D : RelationOn n} {L : Finset (Fin n)}
    (hconn : IsArcConnected D k) (hc : (cut D L).card = k) {a b : Fin n}
    (he : (a, b) ∈ cut D L) (hL : (L.erase a).Nonempty) (hR : (Lᶜ.erase b).Nonempty) :
    2 ≤ (pathsEnding D L a).card ∧ 2 ≤ (pathsStarting D Lᶜ b).card := by
  obtain ⟨ha, hb, _⟩ := mem_cut.1 he
  have hs₁ := pathsEnding_ge_inSide (D := D) ha
  have hs₂ := pathsStarting_ge_outSide (D := D) (Finset.mem_compl.2 hb)
  have h₁ := min_cut_tail_degree hconn hc ha hL
  have h₂ := min_cut_head_degree hconn hc hb hR
  have hp₁ : 0 < (cutTails D L a).card := Finset.card_pos.2 ⟨(a, b), mem_cutTails.2 ⟨he, rfl⟩⟩
  have hp₂ : 0 < (cutHeads D L b).card := Finset.card_pos.2 ⟨(a, b), mem_cutHeads.2 ⟨he, rfl⟩⟩
  omega

theorem exceptional_cut_improves {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    {L : Finset (Fin n)} (hconn : IsArcConnected D 3) (hc : (cut D L).card = 3)
    (hL : ∀ e ∈ cut D L, (L.erase e.1).Nonempty)
    (hR : ∀ e ∈ cut D L, (Lᶜ.erase e.2).Nonempty)
    {a b x y : Fin n} (hab : a ≠ b) (hxy : x ≠ y)
    (hset : cut D L = {(a, x), (b, x), (b, y)}) : Improves D := by
  classical
  let i := (a, x)
  let j := (b, y)
  let k := (b, x)
  have hjk : j ≠ k := fun h => hxy (congrArg Prod.snd h).symm
  have hik : i ≠ k := fun h => hab (congrArg Prod.fst h)
  have hij : i ≠ j := fun h => hab (congrArg Prod.fst h)
  change cut D L = {i, k, j} at hset
  have hi : i ∈ cut D L := by simp [hset]
  have hj : j ∈ cut D L := by simp [hset]
  have hk : k ∈ cut D L := by simp [hset]
  have hei : (cut D L).erase i = {k, j} := by simp [hset, hik, hij]
  have hej : (cut D L).erase j = {i, k} := by
    rw [hset, Finset.erase_insert_of_ne hij, Finset.erase_insert_of_ne hjk.symm]
    simp
  obtain ⟨ha, hx, hax⟩ := mem_cut.1 hi
  obtain ⟨hb, hy, hby⟩ := mem_cut.1 hj
  have hx' : x ∈ Lᶜ := Finset.mem_compl.2 hx
  have hy' : y ∈ Lᶜ := Finset.mem_compl.2 hy
  let Xi := (pathsEnding D L a).card
  let Xj := (pathsEnding D L b).card
  let Yi := (pathsStarting D Lᶜ x).card
  let Yj := (pathsStarting D Lᶜ y).card
  let A := (pathsIn D L b a).card
  let B := (pathsIn D Lᶜ x y).card
  let C := (pathsIn D L a b).card
  let E := (pathsIn D Lᶜ y x).card
  obtain ⟨hXi, _⟩ := counts_at_port hconn hc hi (hL i hi) (hR i hi)
  obtain ⟨_, hYj⟩ := counts_at_port hconn hc hj (hL j hj) (hR j hj)
  have hDegB : 2 ≤ (inSide D L b).card := tail_degree_two hconn hc hj hk hjk rfl (hL j hj)
  have hDegX : 2 ≤ (outSide D Lᶜ x).card := head_degree_two hconn hc hi hk hik rfl (hR i hi)
  have hXj : 3 ≤ Xj := (Nat.add_le_add_right hDegB 1).trans (pathsEnding_ge_inSide hb)
  have hYi : 3 ≤ Yi := (Nat.add_le_add_right hDegX 1).trans (pathsStarting_ge_outSide hx')
  have hA : A ≤ Xi / 2 := by
    have h := pathsIn_first_le_half (x := b) ha hXi
    change 2 * A ≤ Xi at h
    omega
  have hB : B ≤ Yi / 2 := by
    have h := pathsIn_last_le_half (y := y) hx' (D := D) (show 2 ≤ Yi by omega)
    change 2 * B ≤ Yi at h
    omega
  have hC : C ≤ Xj / 2 := by
    have h := pathsIn_first_le_half (x := a) hb (D := D) (show 2 ≤ Xj by omega)
    change 2 * C ≤ Xj at h
    omega
  have hE : E ≤ Yj / 2 := by
    have h := pathsIn_last_le_half (y := x) hy' hYj
    change 2 * E ≤ Yj at h
    omega
  have hA0 : Xi = 2 → A = 0 := pathsIn_empty_of_two_total ha hab hDegB
  have hpositive := exceptional_outer_positive Xi Yi Xj Yj A B C E hXi hYi hXj hYj hA hB hC hE hA0
  let oldI := (crossingPairs D L a x).card
  let oldJ := (crossingPairs D L b y).card
  have hOldI : oldI + (1 + A + B * A) = Xi * Yi := by
    have h := crossingPairs_count hD L a x
    rw [hset, Finset.sum_insert (show i ∉ ({k, j} : Finset (Fin n × Fin n)) by simp [hik, hij]),
      Finset.sum_pair hjk.symm] at h
    simp only [i, j, k, pathsIn_same ha, pathsIn_same hx', Finset.card_singleton, one_mul, mul_one] at h
    rw [Nat.mul_comm Xi Yi]
    simpa only [Nat.add_assoc] using h
  have hOldJ : oldJ + (E * C + E + 1) = Xj * Yj := by
    have h := crossingPairs_count hD L b y
    rw [hset, Finset.sum_insert (show i ∉ ({k, j} : Finset (Fin n × Fin n)) by simp [hik, hij]),
      Finset.sum_pair hjk.symm] at h
    simp only [i, j, k, pathsIn_same hb, pathsIn_same hy', Finset.card_singleton, mul_one] at h
    rw [Nat.mul_comm Xj Yj]
    simpa only [Nat.add_assoc] using h
  let newI := (longPaths (deleteArc D a x) a x).card
  let newJ := (longPaths (deleteArc D b y) b y).card
  have hNewI : newI ≤ C + E * C := by
    have hempty := createdTwo_empty_with_shared_tail hi hc
      (show k ∈ (cut D L).erase i by simp [hei]) (show j ∈ (cut D L).erase i by simp [hei]) hxy
    have h := createdWithOneUpStep_le (D := D) ha hx
    rw [hei, Finset.sum_pair hjk.symm] at h
    simp only [k, j, pathsIn_same hx', Finset.card_singleton, mul_one] at h
    change (createdWithOneUpStep D L a x).card ≤ C + C * E at h
    unfold newI
    rw [created_card_split hi hc, hempty, Finset.card_empty, Nat.add_zero, Nat.mul_comm E C]
    exact h
  have hNewJ : newJ ≤ B * A + B := by
    have hempty := createdTwo_empty_with_shared_head hj hc
      (show i ∈ (cut D L).erase j by simp [hej]) (show k ∈ (cut D L).erase j by simp [hej]) hab
    have h := createdWithOneUpStep_le (D := D) hb hy
    rw [hej, Finset.sum_pair hik] at h
    simp only [i, k, pathsIn_same hb, Finset.card_singleton, one_mul] at h
    change (createdWithOneUpStep D L b y).card ≤ A * B + B at h
    unfold newJ
    rw [created_card_split hj hc, hempty, Finset.card_empty, Nat.add_zero, Nat.mul_comm B A]
    exact h
  have hpos : newI + newJ < oldI + oldJ := by
    have hOi : (oldI : ℤ) + (1 + A + (B : ℤ) * A) = (Xi : ℤ) * Yi := by exact_mod_cast hOldI
    have hOj : (oldJ : ℤ) + ((E : ℤ) * C + E + 1) = (Xj : ℤ) * Yj := by exact_mod_cast hOldJ
    have nI : (newI : ℤ) ≤ C + (E : ℤ) * C := by exact_mod_cast hNewI
    have nJ : (newJ : ℤ) ≤ (B : ℤ) * A + B := by exact_mod_cast hNewJ
    unfold outerBalance at hpositive
    have : (newI : ℤ) + newJ < (oldI : ℤ) + oldJ := by nlinarith only [hOi, hOj, nI, nJ, hpositive]
    exact_mod_cast this
  have hg : newI < oldI ∨ newJ < oldJ := by omega
  rcases hg with h | h
  · exact ⟨a, x, hax, (reverse_decreases_iff hD hax).2
      (h.trans_le (crossingPairs_le_destroyed hD ha hx hax))⟩
  · exact ⟨b, y, hby, (reverse_decreases_iff hD hby).2
      (h.trans_le (crossingPairs_le_destroyed hD hb hy hby))⟩

theorem nonSingleton_cut_improves {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    (hconn : IsArcConnected D 3) {L : Finset (Fin n)} (hc : (cut D L).card = 3)
    (hL : 2 ≤ L.card) (hR : 2 ≤ Lᶜ.card) : Improves D := by
  classical
  have hleft (e : Fin n × Fin n) (he : e ∈ cut D L) : (L.erase e.1).Nonempty := by
    have hm : e.1 ∈ L := by cases e; exact (mem_cut.1 he).1
    rw [← Finset.card_pos, Finset.card_erase_of_mem hm]
    omega
  have hright (e : Fin n × Fin n) (he : e ∈ cut D L) : (Lᶜ.erase e.2).Nonempty := by
    have hm : e.2 ∈ Lᶜ := by cases e; exact Finset.mem_compl.2 (mem_cut.1 he).2.1
    rw [← Finset.card_pos, Finset.card_erase_of_mem hm]
    omega
  by_cases hs : ∀ e ∈ cut D L, headUnused D L e ∨ tailUnused D L e
  · exact nonexceptional_cut_improves hD hconn hc hleft hright hs
  · push Not at hs
    obtain ⟨e, he, hh, ht⟩ := hs
    obtain ⟨a, b, x, y, hab, hxy, he⟩ := cut_shape_of_used_head_and_tail hc he hh ht
    exact exceptional_cut_improves hD hconn hc hleft hright hab hxy he

end ReidProof

/- CyclicComparison -/
namespace ReidProof

section

variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def scoreAt (D : TriangleVertex V → TriangleVertex V → Prop) (q : List V) : ℤ :=
  ∑ v ∈ firstLabels D q, coreScore D q v

private theorem credit_sum (D : TriangleVertex V → TriangleVertex V → Prop) :
    (reservedOutputs D).card = ∑ q ∈ corePaths D, ∑ v ∈ firstLabels D q, creditAt D q v := by
  classical
  let S := fun q : List V => (firstLabels D q).filter (fun v => hasDeficit D q v ∧ (extension D q v).isSome)
  have he : paidKeys D = (corePaths D).sigma S := by
    ext ⟨q, v⟩
    simp only [paidKeys, Finset.mem_filter, mem_deficitKeys, Finset.mem_sigma, S, and_assoc]
  rw [reservedOutputs_card, he, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro q _
  exact Finset.natCast_card_filter (R := ℕ) _ _

private theorem score_decomposition (D : TriangleVertex V → TriangleVertex V → Prop) :
    (∑ q ∈ corePaths D, scoreAt D q) = ((allBaselineSupply D).card : ℤ) -
      (∑ q ∈ corePaths D, ∑ v ∈ firstLabels D q, ((demandsAt D q v).card : ℤ)) +
      (reservedOutputs D).card := by
  rw [baseline_supply_card, credit_sum]
  simp only [scoreAt, coreScore, Nat.cast_sum, Nat.cast_ofNat, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

private theorem long_balance {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hTri : ∀ v, D (.inl v) (.inl (successor v)))
    (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card) :
    0 ≤ (∑ q ∈ (corePaths D).filter (fun q => 3 ≤ q.length), scoreAt D q) + (longFreeOutputs D).card := by
  classical
  let orders := (allOrders D).filter (fun c => 3 ≤ c.length)
  have hNonneg (c : Cycle V) (hc : c ∈ orders) : 0 ≤ orderScore D c + (freeOnOrder D c).card := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hc).1
    exact orderScore_add_free hOrient hTri hdeg hq
  have hDisjoint : (orders : Set (Cycle V)).PairwiseDisjoint (freeOnOrder D) := by
    intro a _ b _ hne
    change Disjoint (freeOnOrder D a) (freeOnOrder D b)
    rw [Finset.disjoint_left]
    intro p ha hb
    exact hne ((Finset.mem_filter.1 ha).2.2.symm.trans (Finset.mem_filter.1 hb).2.2)
  have hPool : orders.biUnion (freeOnOrder D) ⊆ longFreeOutputs D := by
    intro p hp
    obtain ⟨c, hc, hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨hExtra, hFree, he⟩ := Finset.mem_filter.1 hp
    have hLen := (Finset.mem_filter.1 hc).2
    have hcLen := congrArg Cycle.length he
    rw [Cycle.length_coe] at hcLen
    exact Finset.mem_filter.2 ⟨hExtra, hFree, hcLen.symm ▸ hLen⟩
  have hCard := Finset.card_le_card hPool
  rw [Finset.card_biUnion hDisjoint] at hCard
  have hCardZ : (∑ c ∈ orders, ((freeOnOrder D c).card : ℤ)) ≤ (longFreeOutputs D).card := by
    exact_mod_cast hCard
  have hSum := Finset.sum_nonneg (s := orders) (fun c hc => hNonneg c hc)
  rw [Finset.sum_add_distrib] at hSum
  have hScore := orderScore_sum_filter D (fun c => 3 ≤ c.length)
  change (∑ c ∈ orders, orderScore D c) = _ at hScore
  rw [hScore] at hSum
  simp only [Cycle.length_coe] at hSum
  change 0 ≤ (∑ q ∈ (corePaths D).filter (fun q => 3 ≤ q.length), scoreAt D q) +
    ∑ c ∈ orders, ((freeOnOrder D c).card : ℤ) at hSum
  omega

private theorem short_balance {D : TriangleVertex V → TriangleVertex V → Prop}
    (hOrient : ∀ x y, x ≠ y → (D x y ↔ ¬ D y x)) (hdeg : ∀ i, 2 ≤ (coreNeighbors D i).card) :
    2 * ((neighborBand (coreNeighbors D) 2).card : ℤ) + 9 * ((neighborBand (coreNeighbors D) 3).card : ℤ) ≤
      ∑ q ∈ (corePaths D).filter (fun q => q.length ≤ 2), scoreAt D q := by
  classical
  let single : V ↪ List V := ⟨fun x => [x], fun _ _ h => (List.cons.inj h).1⟩
  have hSub : Finset.univ.map single ⊆ (corePaths D).filter (fun q => q.length ≤ 2) := by
    intro q hq
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hq
    change [x] ∈ (corePaths D).filter (fun q => q.length ≤ 2)
    exact Finset.mem_filter.2 ⟨by simp, by simp⟩
  have hLe := Finset.sum_le_sum_of_subset_of_nonneg hSub (f := scoreAt D) (fun q hq _ =>
    Finset.sum_nonneg (fun _ _ => short_score_nonneg hOrient hdeg (Finset.mem_filter.1 hq).1
      (Finset.mem_filter.1 hq).2))
  rw [Finset.sum_map] at hLe
  have hExact : (∑ x, scoreAt D (single x)) =
      2 * ((neighborBand (coreNeighbors D) 2).card : ℤ) + 9 * ((neighborBand (coreNeighbors D) 3).card : ℤ) := by
    have hBand (k : ℕ) : (∑ x, if x ∈ neighborBand (coreNeighbors D) k then (1 : ℤ) else 0) =
        (neighborBand (coreNeighbors D) k).card := by
      rw [← Finset.natCast_card_filter]
      simp
    change (∑ x, ∑ v ∈ firstLabels D [x], coreScore D [x] v) = _
    simp only [single_core_score_sum D hOrient hdeg, Finset.sum_add_distrib, ← Finset.mul_sum, hBand]
  rwa [hExact] at hLe

theorem cyclic_path_comparison : CyclicPathComparison := by
  classical
  intro V inst D _ hOrient hTri hdeg
  have hShort := short_balance hOrient hdeg
  have hLong := long_balance hOrient (fun v => (hTri v (successor v)).2 rfl) hdeg
  have hSplit : (∑ q ∈ (corePaths D).filter (fun q => q.length ≤ 2), scoreAt D q) +
      (∑ q ∈ (corePaths D).filter (fun q => 3 ≤ q.length), scoreAt D q) = ∑ q ∈ corePaths D, scoreAt D q := by
    have hGen : (corePaths D).filter (fun q => 3 ≤ q.length) =
        (corePaths D).filter (fun q => ¬ q.length ≤ 2) := by
      ext q
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => by omega)
    rw [hGen]
    exact Finset.sum_filter_add_sum_filter_not (corePaths D) (fun q : List V => q.length ≤ 2) (scoreAt D)
  have hScore := score_decomposition D
  have hDemand := cyclic_demand_upper D hTri
  have hSupply := output_card_lower D hOrient hTri
  have hLast := short_free_with_baseline D hOrient hdeg
  zify at hDemand hSupply hLast ⊢
  omega

end

open OMA.S_reid_conjecture_adam_three_arc_connected_tournaments in
theorem reid {n : ℕ} {D : RelationOn n} (hD : IsTournament D)
    (h3 : IsArcConnected D 3) (h4 : ¬ IsArcConnected D 4) : Improves D :=
  reid_of_cut_cases nonSingleton_cut_improves (cyclic_singleton_of_comparison cyclic_path_comparison) hD h3 h4

end ReidProof

theorem OMA.solution : type_of% @OMA.S_reid_conjecture_adam_three_arc_connected_tournaments.main := by
  intro n adj hLoop hOrient hThree hFour
  exact ReidProof.reid ⟨hLoop, hOrient⟩ hThree hFour
