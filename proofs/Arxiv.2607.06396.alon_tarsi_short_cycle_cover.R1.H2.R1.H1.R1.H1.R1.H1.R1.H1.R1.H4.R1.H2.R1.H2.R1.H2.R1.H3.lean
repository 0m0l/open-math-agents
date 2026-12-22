import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
Two disjoint seven-cycles with a perfect matching between or within them.
Rotate the cycles to place one crossing pair at the two origins. The cut
bound rules out a single crossing, and triangle-freeness forbids chords of
length two. Under these conditions there are two even sets covering all
edges. This contradicts the obstruction assumed in this branch.
-/

open SimpleGraph Finset
namespace SevenPair

private abbrev Port := Fin 7 ⊕ Fin 7
local instance : BEq Port := ⟨fun x y => decide (x = y)⟩
local instance : LawfulBEq Port where
  eq_of_beq := by intro a b h; exact of_decide_eq_true h
  rfl := by intro a; change decide (a = a) = true; simp
private def nxt : Port → Port := Sum.map (· + 1) (· + 1)
private def prv : Port → Port := Sum.map (· - 1) (· - 1)
private def side : Port → Bool := Sum.elim (fun _ => true) (fun _ => false)
private def ports : List Port :=
  [.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,
   .inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6]

/- A bit position represents two candidate even edge sets. At each vertex the
two ring edges determine the matching edge by parity. Columns are stored as
integers so a single intersection can filter all candidates at once. -/
private def universeBits : ℕ := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def spoke1 : Port → ℕ
  | .inl i => ![0xfffffff0000000ffffffffffc000fffc00000000000003fffffffffffffffff0000000fffc000ffffffffffc000,
    0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xffffffffffc00000000000003ffffffc000fffffff0003fff00000000003fff0000000fffc0000003ffffffffff,
    0xffffffffffffffffffffffffc000fffffffffffffffffffff0003fffffffffffffffff0003ffffffc000ffffffffffffff,
    0xfffffff0000000ffffffffffc000fffffff0003ffffffffff0000000ffffffffffc000fffffff0003ffffffc0000003fff,
    0xffffffffffc000fffffffffffffffffc000fffffff0003ffffffffffffffffffffc000fffffffffffffffffffff] i
  | .inr i => ![0x3bbd675755eeef4cc3330d55e75a9d6acfff3ffcffdd6a75aaffdc00dd6acfff3ff7ff9ffe7ff9d6acffdd6a7ff9ffe7ff9ffe,
    0x177fdb5b5555dffcc0f3035555d55755f3ffcfff3fd7555d557fff001755f3ffcffaffebffaffd755f3fd755affebffaffebff,
    0x277fbb5b5559dffcc0f302b55aad6ab5ff3ffcfff3eab5aad7aff3c02ab5ff3ffcfd7ff5ffd7feab5ff3eab5d7ff5ffd7ff5ff,
    0x39bf67e7555e6fcfc03f02ae5a7aa9eafcfff3ffcfe9eaa7abd7f0f029eafcfff3ffaffebffafe9eafcfe9eafaffebffaffebf,
    0x3eaf6cb7b55fabc3f00fc2aab557955effcfff3ffcd55e557bfaf03c155effcfff3fd7ff5ffd7d55effcd55efd7ff5ffd7ff5f,
    0x37576b5bee5dd5ccfc33f1eaada576953ffcfff3fff695da57fd700f36953ffcfffffaffebffaf6953fff695ffaffebffaffeb,
    0x3bfa675c5bbefe8c0f303d5baaaaeaabfff3ffcfff2aabaaafffa003eaabfff3ffcffd7ff5ffd6aabfff2aabffd7ff5ffd7ff5] i

private def spoke2 : Port → ℕ
  | .inl i => ![0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xfffffffffffffffffc000fffffff0000000fffc000fffc0000003ffffffc0000000000fffffff0003fffffffffffffffff,
    0x3ffffffffffffffffffffffffffffffffffc000ffffffffffc000fffffffffffffffffc000fffffff0003fffffffffffffffff,
    0x3fff00000000003ffffffffff0003ffffffffff0003ffffffc000fffffff0003fffffffffffffc000fffffff0000000fffffff,
    0x3ffffffffffffffffffffffffffffffffffffffffffffffffc000ffffffffffc000fffffffffffffffffffffffffffffffffff,
    0x3fffffffffffffc0000003ffffffc000fffc000fffffff0000000fffc000fffc000fffc0000003fff0000000fffffff0000000] i
  | .inr i => ![0xcc3fafaff3330fbbdeef7ff3cfff3ff75a9d6a75ab3ffcfff003bff73ff75a9d6abff6ffdbff73ff75ab3ffbff6ffdbff6ffd,
    0x3cc035f5ffff30177f5dfcffff3ffcff5d557555d57cfff3ffc005fffcff5d557555ffd7ff5fffcff5d57cff5ffd7ff5ffd7ff,
    0x3cc0c5f5ffff30277f9dffcffff3ffcfaad6ab5aad7fcfff3cf00ebfffcfaad6ab5ebffaffebfffcfaad7fcfebffaffebffaff,
    0xfc0fa3afff3f039bfe6fff3ffcfff3fa7aa9eaa7abf3ffcfc3c0f5fff3fa7aa9eaf5ffd7ff5fff3fa7abf3ff5ffd7ff5ffd7f,
    0x3f0ffcacff0fc3eaffabfffcffcfff3557955e557bff3ffcc0f0febfff3557955efebffaffebfff3557bff3febffaffebffaf,
    0xcfcf5f533f33f3757dd5f3ff3ffcfffda57695da54fff3ffc03cff5cfffda57695ff5ffd7ff5cfffda54fffff5ffd7ff5ffd7,
    0xc0ffafffcc303fbfaefebfcffff3ffcaaaeaabaaafffcfff000fffebffcaaaeaabffebffaffebffcaaafffcffebffaffebffa] i

private def ring1 : Port → ℕ
  | .inl i => ![0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x0,
    0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x3ffffffffff00000000003fffffffffffffc0000003fff0000000fffc000ffffffffffc000fffffff0003ffffffc0000000000,
    0x3fff0000000ffffffffffc0000003fff0003ffffffc000ffffffffffffff00000000003ffffffc000fffffff0003ffffffffff,
    0x3fffffffffffffffff0003fffffffffffffc000fffffff0000000fffffffffffffffffffff0003ffffffc000ffffffffffc000,
    0x3ffffffffff0000000fffffff00000000003fff0003fffffffffffffc00000000000000000fffffff0003fff00000000003fff] i
  | .inr i => ![0x2eeabcbcbbbbbab33fccfebbbaafeabfff03fc0ff02abfaaffaaa3ffeabfff03fc0d557555d556abfff02abfd557555d557555,
    0x399567e7eeee654fff3ffdeeef7abdea0cfc33f0cffdeaf7aad55cfffdea0cfc33f7aa9eaa7aabdea0cffdea7aa9eaa7aa9eaa,
    0x1eeadcbcbbb7bab33fccff5bb5d7d75ff3c3cf0f3c175f5d7d7aaf3fd75ff3c3cf0ad56b55ad5575ff3c175fad56b55ad56b55,
    0x2755bb5beee9d57cfff3fdf5efad7eb50f3c3cf0f3feb5fad6ad5fcffeb50f3c3cf57a95ea57abeb50f3feb557a95ea57a95ea,
    0x19fad7ec5bb67ebf0ffc3f5f5afaebebf0f3c3cf0f2bebafad57aff3ebebf0f3c3caad6ab5aad6bebf0f2bebaad6ab5aad6ab5,
    0x2eadbcb7b5ebab73f3cfceb5f75f9d7ecf0f3c3cf0dd7e75faaadffcdd7ecf0f3c3557955e5579d7ecf0dd7e557955e557955e,
    0x1557dbebee5555fffcfff3ee5df577d530fcc3f30ff7d5df55557fff37d530fcc3faaaeaabaaaf7d530ff7d5aaaeaabaaaeaab] i

private def ring2 : Port → ℕ
  | .inl i => ![0x0,
    0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x3fff000000000000000003fff0000000fffffff0003fff0003ffffffc0000003ffffffffff0000000fffc00000000000000000,
    0xfffffffffffffffffc000fffffff0003ffffffc000fffffff0003ffffffc0000003fffffffffffffffffffffffffffffff,
    0x3fffffffffffffc0000003ffffffc000fffc000fffffff0003ffffffc000ffffffffffc0000003fff0000000fffffff0000000,
    0x3ffffffc0000003fff0003fff0000000fffffff0003fff0003fff0003ffffffc000fffffff0000000fffffff,
    0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff] i
  | .inr i => ![0x333fcfcfcccccfeeeabbabcccff03fc0aafeabfaafffc0ff00fffeaabfc0aafeabfeaabaaaeaabfc0aafffc0eaabaaaeaabaaa,
    0xffffa3a3333fff995e6573330cfc33ff7abdeaf7a833f0cff3ffb55433ff7abdeab556d55b55433ff7a833fb556d55b556d55,
    0x333f3fcfcccccfdeea7ba8fccf3c3cf05d7d75f5d7fcf0f3c3cff5eabcf05d7d75f5ea97aa5eabcf05d7fcf05ea97aa5ea97aa,
    0x3cffc5f5333f3fe7559d570f30f3c3cffad7eb5fad43cf0f3ff3fab543cffad7eb5ab56ad5ab543cffad43cfab56ad5ab56ad5,
    0x3f0f3a3ffccfc3d9fa67e8f0ff0f3c3cafaebebafafc3cf0f3fcf55ebc3cafaebeb55e957a55ebc3cafafc3c55e957a55e957a,
    0x33f3cfcacf3cfceeadbab7cf0cf0f3c375f9d7e75fb3c3cf0fff3aab73c375f9d7eaab6aadaab73c375fb3c3aab6aadaab6aad,
    0x3ffc353533ffff1557555c33f30fcc3fdf577d5df54c3f30ffffc555cc3fdf577d5555d557555cc3fdf54c3f555d557555d557] i

private def agree (i j : Port) : ℕ :=
  universeBits ^^^ ((spoke1 i ^^^ spoke1 j) ||| (spoke2 i ^^^ spoke2 j))

private def ordinary (i j : Port) : Bool :=
  j != nxt i && j != prv i && j != nxt (nxt i) && j != prv (prv i)

private def allowed (i j : Port) : Bool :=
  if i = .inl 0 then j == .inr 0 else ordinary i j

private def cost (i j : Port) : ℕ := if side i == side j then 0 else 2

private def scan : ℕ → List Port → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | _+1, [], b, z => b != 0 || z != 0
  | n+1, i :: l, b, z => l.all fun j =>
    !allowed i j || scan n (l.erase j) (b - cost i j) (z &&& agree i j)


private theorem valid : ∀ i : Port,
    (ring1 i ||| ring2 i) = universeBits ∧
    (spoke1 i ||| spoke2 i) = universeBits ∧
    spoke1 i = (ring1 i ^^^ ring1 (prv i)) ∧
    spoke2 i = (ring2 i ^^^ ring2 (prv i)) := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem test_7_4 :
    scan 6 [.inl 2, .inl 3, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6] 2 (((universeBits) &&& agree (.inl 0) (.inr 0)) &&& agree (.inl 1) (.inl 4)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem test_7_5 :
    scan 6 [.inl 2, .inl 3, .inl 4, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6] 2 (((universeBits) &&& agree (.inl 0) (.inr 0)) &&& agree (.inl 1) (.inl 5)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem test_7_8 :
    scan 6 [.inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6] 0 (((universeBits) &&& agree (.inl 0) (.inr 0)) &&& agree (.inl 1) (.inr 1)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem test_7_9 :
    scan 6 [.inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 3, .inr 4, .inr 5, .inr 6] 0 (((universeBits) &&& agree (.inl 0) (.inr 0)) &&& agree (.inl 1) (.inr 2)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem test_7_10 :
    scan 6 [.inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 4, .inr 5, .inr 6] 0 (((universeBits) &&& agree (.inl 0) (.inr 0)) &&& agree (.inl 1) (.inr 3)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem test_7_11 :
    scan 6 [.inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 5, .inr 6] 0 (((universeBits) &&& agree (.inl 0) (.inr 0)) &&& agree (.inl 1) (.inr 4)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem test_7_12 :
    scan 6 [.inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 6] 0 (((universeBits) &&& agree (.inl 0) (.inr 0)) &&& agree (.inl 1) (.inr 5)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem test_7_13 :
    scan 6 [.inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5] 0 (((universeBits) &&& agree (.inl 0) (.inr 0)) &&& agree (.inl 1) (.inr 6)) = true := by decide +kernel

private theorem test_7 :
    scan 7 [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6] 2 ((universeBits) &&& agree (.inl 0) (.inr 0)) = true := by
  rw [scan, List.all_eq_true]
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rw [Bool.or_eq_true]; exact (Or.inr test_7_4)
  · rw [Bool.or_eq_true]; exact (Or.inr test_7_5)
  · rfl
  · rw [Bool.or_eq_true]; exact (Or.inr test_7_8)
  · rw [Bool.or_eq_true]; exact (Or.inr test_7_9)
  · rw [Bool.or_eq_true]; exact (Or.inr test_7_10)
  · rw [Bool.or_eq_true]; exact (Or.inr test_7_11)
  · rw [Bool.or_eq_true]; exact (Or.inr test_7_12)
  · rw [Bool.or_eq_true]; exact (Or.inr test_7_13)


private theorem test : scan 8 ports 4 universeBits = true := by
  unfold ports
  rw [scan, List.all_eq_true]
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [Bool.or_eq_true]
    exact Or.inr test_7
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private def crossing (m : Port → Port) (l : List Port) : Finset Port :=
  l.toFinset.filter fun i => side i ≠ side (m i)

private theorem drop_pair (m : Port → Port) (hm : Function.Involutive m)
    (i : Port) (l : List Port) :
    (crossing m (i :: l)).card ≤ (crossing m (l.erase (m i))).card + cost i (m i) := by
  let S := crossing m (l.erase (m i))
  have keep (x : Port) (hx : x ∈ crossing m (i :: l)) (hi : x ≠ i) (hj : x ≠ m i) : x ∈ S := by
    obtain ⟨ha, hb⟩ := mem_filter.mp hx
    have hx' := (List.mem_cons.mp (List.mem_toFinset.mp ha)).resolve_left hi
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((List.mem_erase_of_ne hj).mpr hx'), hb⟩
  by_cases he : side i = side (m i)
  · simp only [cost, he, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
    apply card_le_card
    intro x hx
    have h := (mem_filter.mp hx).2
    apply keep x hx
    · exact fun e => h (e ▸ he : side x = side (m x))
    · rintro rfl'
      rw [rfl', hm] at h
      exact h he.symm
  · have sub : crossing m (i :: l) ⊆ insert i (insert (m i) S) := by
      intro x hx
      simp only [mem_insert]
      exact or_iff_not_imp_left.mpr fun hi => or_iff_not_imp_left.mpr fun hj => keep x hx hi hj
    have hc : cost i (m i) = 2 := by simp [cost, he]
    rw [hc]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_insert_le _ _) 1))

/-- At each branch the involution picks one of the tested partners, and
the two endpoints account for at most two directed crossings. -/
private theorem sound (m : Port → Port) (hm : Function.Involutive m)
    (hn : ∀ i, m i ≠ i) (ha : ∀ i, allowed i (m i) = true)
    (n : ℕ) (l : List Port) (b z : ℕ) (hd : l.Nodup)
    (hc : ∀ x ∈ l, m x ∈ l) (hb : b ≤ (crossing m l).card)
    (ok : scan n l b z = true) :
    ∃ k, z.testBit k = true ∧ ∀ i ∈ l, (agree i (m i)).testBit k = true := by
  induction n generalizing l b z with
  | zero => simp [scan] at ok
  | succ n ih =>
    cases l with
    | nil =>
      simp [crossing] at hb
      simp [scan, hb] at ok
      by_contra! h
      apply ok
      apply Nat.eq_of_testBit_eq
      intro k
      simpa using h k
    | cons i l =>
      have hi := List.nodup_cons.mp hd
      have hj := (List.mem_cons.mp (hc i (by simp))).resolve_left (hn i)
      rw [scan, List.all_eq_true] at ok
      have step := ok (m i) hj
      simp only [ha, Bool.not_true, Bool.false_or] at step
      have closed : ∀ x ∈ l.erase (m i), m x ∈ l.erase (m i) := by
        intro x hx
        obtain ⟨hne, hxl⟩ := hi.2.mem_erase_iff.mp hx
        have hmi : m x ≠ i := fun h => hne ((hm x).symm.trans (congrArg m h))
        exact hi.2.mem_erase_iff.mpr ⟨fun h => hi.1 (hm.injective h ▸ hxl),
          (List.mem_cons.mp (hc x (List.mem_cons_of_mem i hxl))).resolve_left hmi⟩
      have smaller := Nat.sub_le_iff_le_add.mpr (hb.trans (drop_pair m hm i l))
      obtain ⟨k, hk, rest⟩ := ih _ _ _ (hi.2.erase _) closed smaller step
      rw [Nat.testBit_and, Bool.and_eq_true] at hk
      refine ⟨k, hk.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hk.2
      by_cases he : x = m i
      · rw [he, hm]
        have symm : agree (m i) i = agree i (m i) := by
          unfold agree
          rw [Nat.xor_comm (spoke1 (m i)), Nat.xor_comm (spoke2 (m i))]
        rw [symm]
        exact hk.2
      exact rest x (hi.2.mem_erase_iff.mpr ⟨he,hx⟩)

private theorem chosen (m : Port → Port) (hm : Function.Involutive m)
    (hn : ∀ i, m i ≠ i) (ha : ∀ i, allowed i (m i) = true)
    (hb : 4 ≤ (crossing m ports).card) :
    ∃ r s : Port → Bool,
      (∀ i, (r i || s i) = true) ∧
      (∀ i, ((r i ^^ r (prv i)) || (s i ^^ s (prv i))) = true) ∧
      (∀ i, (r i ^^ r (prv i)) = (r (m i) ^^ r (prv (m i)))) ∧
      (∀ i, (s i ^^ s (prv i)) = (s (m i) ^^ s (prv (m i)))) := by
  have full : ∀ i : Port, i ∈ ports := by decide +kernel
  obtain ⟨k,hk,h⟩ := sound m hm hn ha 8 ports 4 universeBits (by decide +kernel)
    (fun i _ => full (m i)) hb test
  have compat (i) : (spoke1 i).testBit k = (spoke1 (m i)).testBit k ∧
      (spoke2 i).testBit k = (spoke2 (m i)).testBit k := by
    have e := h i (full i)
    simp only [agree,Nat.testBit_xor,Nat.testBit_or,hk] at e
    generalize (spoke1 i).testBit k = a, (spoke1 (m i)).testBit k = b,
      (spoke2 i).testBit k = c, (spoke2 (m i)).testBit k = d at e ⊢
    revert e
    exact (by decide : ∀ a b c d : Bool, (true ^^ ((a ^^ b) || (c ^^ d))) = true →
      a = b ∧ c = d) a b c d
  refine ⟨fun i => (ring1 i).testBit k, fun i => (ring2 i).testBit k, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← Nat.testBit_or, (valid i).1, hk]
  · intro i
    rw [← Nat.testBit_xor, ← Nat.testBit_xor, ← (valid i).2.2.1, ← (valid i).2.2.2,
      ← Nat.testBit_or, (valid i).2.1, hk]
  · intro i
    rw [← Nat.testBit_xor, ← Nat.testBit_xor, ← (valid i).2.2.1, ← (valid (m i)).2.2.1]
    exact (compat i).1
  · intro i
    rw [← Nat.testBit_xor, ← Nat.testBit_xor, ← (valid i).2.2.2, ← (valid (m i)).2.2.2]
    exact (compat i).2

private theorem rot (i : Port) : nxt (prv i) = i ∧ prv (nxt i) = i ∧
    nxt i ≠ prv i ∧ side (nxt i) = side i ∧ side (prv i) = side i := by
  revert i
  decide +kernel

private theorem indexCycle {V : Type} {F : SimpleGraph V} {u : V}
    (p : F.Walk u u) (hp : p.IsCycle) (hl : p.length = 7) :
    ∃ f : Fin 7 ↪ V, (∀ x, x ∈ p.toSubgraph.verts ↔ ∃ i, f i = x) ∧
      ∀ i, F.Adj (f i) (f (i+1)) := by
  let f : Fin 7 ↪ V := ⟨fun i => p.getVert i.val, by
    intro i j h
    apply Fin.ext
    apply hp.getVert_injOn' _ _ h
    · change i.val ≤ p.length - 1
      omega
    · change j.val ≤ p.length - 1
      omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro x
    rw [Walk.mem_verts_toSubgraph]
    constructor
    · intro hx
      obtain ⟨i, hi, hb⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases h : i < 7
      · exact ⟨⟨i,h⟩,hi⟩
      have he : i = p.length := by omega
      refine ⟨0, ?_⟩
      change p.getVert 0 = x
      simpa [he] using hi
    · rintro ⟨i,rfl⟩
      exact Walk.getVert_mem_support p _
  · intro i
    have he : f (i+1) = p.getVert (i.val+1) := by
      change p.getVert ((i.val+1)%7) = _
      by_cases h : i.val+1 < 7
      · rw [Nat.mod_eq_of_lt h]
      have hi : i.val+1 = 7 := by omega
      rw [hi, show 7 % 7 = 0 by decide, ← hl]
      simp
    rw [he]
    exact p.adj_getVert_succ (by omega : i.val < p.length)

private theorem label {V : Type} {F : SimpleGraph V} {u v : V}
    (p : F.Walk u u) (q : F.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle)
    (hl : p.length = 7) (hr : q.length = 7)
    (hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (hu : ∀ a, a ∈ p.toSubgraph.verts ∨ a ∈ q.toSubgraph.verts) :
    ∃ e : Port ≃ V, (∀ i, F.Adj (e i) (e (nxt i))) ∧
      ∀ i, e i ∈ p.toSubgraph.verts ↔ side i = true := by
  obtain ⟨f,hf,af⟩ := indexCycle p hp hl
  obtain ⟨g,hg,ag⟩ := indexCycle q hq hr
  have left (i) := (hf (f i)).mpr ⟨i,rfl⟩
  have right (j) := (hg (g j)).mpr ⟨j,rfl⟩
  have ne (i j) : f i ≠ g j := fun h => Set.disjoint_left.mp hd (left i) (h.symm ▸ right j)
  let a : Port → V := Sum.elim f g
  have bij : Function.Bijective a := by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (f.injective h)
      · exact (ne i j h).elim
      · exact (ne j i h.symm).elim
      · exact congrArg Sum.inr (g.injective h)
    · intro x
      rcases hu x with h | h
      · obtain ⟨i,rfl⟩ := (hf x).mp h
        exact ⟨.inl i,rfl⟩
      · obtain ⟨i,rfl⟩ := (hg x).mp h
        exact ⟨.inr i,rfl⟩
  refine ⟨Equiv.ofBijective a bij, ?_, ?_⟩
  · rintro (i|i)
    · exact af i
    · exact ag i
  · rintro (i|i)
    · exact iff_of_true (left i) rfl
    · exact iff_of_false (fun h => Set.disjoint_left.mp hd h (right i)) Bool.false_ne_true

private def pick (r : Port → Bool) (i j : Port) : Bool :=
  if j = nxt i then r i else if j = prv i then r (prv i) else r i ^^ r (prv i)

private theorem pickNext (r : Port → Bool) (i : Port) : pick r i (nxt i) = r i := by
  simp [pick]

private theorem pickPrev (r : Port → Bool) (i : Port) : pick r i (prv i) = r (prv i) := by
  simp [pick, (rot i).2.2.1.symm]

private theorem pickMatch (r : Port → Bool) (m : Port → Port)
    (hs : ∀ i, m i ≠ nxt i ∧ m i ≠ prv i) (i : Port) :
    pick r i (m i) = (r i ^^ r (prv i)) := by
  simp [pick, (hs i).1, (hs i).2]

private theorem symmetricPick (r : Port → Bool) (m : Port → Port)
    (hm : Function.Involutive m) (hs : ∀ i, m i ≠ nxt i ∧ m i ≠ prv i)
    (hc : ∀ i, (r i ^^ r (prv i)) = (r (m i) ^^ r (prv (m i))))
    (i j : Port) (h : j = nxt i ∨ j = prv i ∨ j = m i) :
    pick r i j = pick r j i := by
  rcases h with rfl | rfl | rfl
  · have h := pickPrev r (nxt i)
    rw [(rot i).2.1] at h
    exact (pickNext r i).trans h.symm
  · have h := pickNext r (prv i)
    rw [(rot i).1] at h
    exact (pickPrev r i).trans h.symm
  · have h := pickMatch r m hs (m i)
    rw [hm] at h
    rw [pickMatch r m hs, h, hc i]

private theorem evenThree {E : Type} [DecidableEq E] (a b c : E)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (P : E → Prop) [DecidablePred P]
    (u v : Bool) (ha : P a ↔ u = true) (hb : P b ↔ v = true)
    (hc : P c ↔ (u ^^ v) = true) :
    Even (({a,b,c} : Finset E).filter P).card := by
  have h : a ∉ ({b,c} : Finset E) := by simp [ab,ac]
  rw [card_filter, sum_insert h, sum_insert (by simpa using bc), sum_singleton]
  cases u <;> cases v <;> simp [ha,hb,hc]

private theorem makeRow {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (deg : ∀ v, G.degree v = 3)
    (e : Port ≃ V) (m : Port → Port) (hm : Function.Involutive m)
    (hs : ∀ i, m i ≠ nxt i ∧ m i ≠ prv i)
    (adj : ∀ i j, G.Adj (e i) (e j) ↔ j = nxt i ∨ j = prv i ∨ j = m i)
    (r : Port → Bool)
    (hc : ∀ i, (r i ^^ r (prv i)) = (r (m i) ^^ r (prv (m i)))) :
    ∃ S ⊆ G.edgeFinset, (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      ∀ i j, G.Adj (e i) (e j) → pick r i j = true → s(e i,e j) ∈ S := by
  classical
  let P (a : Sym2 V) := ∃ i j, a = s(e i,e j) ∧ pick r i j = true
  have iffP (i j) (h : G.Adj (e i) (e j)) : P s(e i,e j) ↔ pick r i j = true := by
    constructor
    · rintro ⟨x,y,hxy,hp⟩
      simp only [Sym2.eq_iff, e.injective.eq_iff] at hxy
      rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hp
      · exact (symmetricPick r m hm hs hc _ _ ((adj _ _).mp h)).trans hp
    · exact fun hp => ⟨i,j,rfl,hp⟩
  refine ⟨G.edgeFinset.filter P, filter_subset _ _, ?_, fun i j h hp =>
    mem_filter.mpr ⟨mem_edgeFinset.mpr h,(iffP i j h).mpr hp⟩⟩
  intro v
  obtain ⟨i,rfl⟩ := e.surjective v
  let a (j : Port) := s(e i,e j)
  have inj : Function.Injective a := by
    intro j k he
    simp only [a,Sym2.eq_iff,e.injective.eq_iff] at he
    rcases he with ⟨_,h⟩|⟨h,h'⟩
    · exact h
    · exact h'.trans h
  have ab := inj.ne (rot i).2.2.1
  have ac := inj.ne (hs i).1.symm
  have bc := inj.ne (hs i).2.symm
  have ha := (adj i (nxt i)).mpr (.inl rfl)
  have hb := (adj i (prv i)).mpr (.inr (.inl rfl))
  have hd := (adj i (m i)).mpr (.inr (.inr rfl))
  have mem (j) (hj : G.Adj (e i) (e j)) : a j ∈ G.incidenceFinset (e i) := by
    rw [incidenceFinset_eq_filter]
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr hj, Sym2.mem_mk_left _ _⟩
  have inc : G.incidenceFinset (e i) = {a (nxt i),a (prv i),a (m i)} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem _ ha,mem _ hb,mem _ hd⟩
    · rw [card_incidenceFinset_eq_degree,deg]
      simp [ab,ac,bc]
  rw [Finset.filter_comm, ← incidenceFinset_eq_filter, inc]
  apply evenThree _ _ _ ab ac bc P (r i) (r (prv i))
  · rw [iffP i _ ha, pickNext]
  · rw [iffP i _ hb, pickPrev]
  · rw [iffP i _ hd, pickMatch r m hs]

private theorem ringNeighbors {V : Type} (F : SimpleGraph V)
    (e : Port ≃ V) (step : ∀ i, F.Adj (e i) (e (nxt i)))
    (hF : ∀ v, (F.neighborSet v).ncard = 2) (i j : Port) :
    F.Adj (e i) (e j) ↔ j = nxt i ∨ j = prv i := by
  have back := (step (prv i)).symm
  rw [(rot i).1] at back
  have eq : ({e (nxt i),e (prv i)} : Set V) = F.neighborSet (e i) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ ((Set.finite_of_ncard_ne_zero (by rw [hF]; decide)))
    · rintro x (rfl|hx)
      · exact step i
      · rw [Set.mem_singleton_iff] at hx
        exact hx.symm ▸ back
    · rw [hF, Set.ncard_pair (e.injective.ne (rot i).2.2.1)]
  change e j ∈ F.neighborSet (e i) ↔ _
  rw [← eq]
  simp

private theorem twoRows {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (deg : ∀ v, G.degree v = 3)
    (e : Port ≃ V) (m : Port → Port) (hm : Function.Involutive m)
    (hn : ∀ i, m i ≠ i) (hs : ∀ i, m i ≠ nxt i ∧ m i ≠ prv i)
    (adj : ∀ i j, G.Adj (e i) (e j) ↔ j = nxt i ∨ j = prv i ∨ j = m i)
    (ha : ∀ i, allowed i (m i) = true)
    (hb : 4 ≤ (crossing m ports).card) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v,Even (S.filter (v ∈ ·)).card) ∧
      (∀ v,Even (T.filter (v ∈ ·)).card) := by
  obtain ⟨r,s,hr,hd,cr,cs⟩ := chosen m hm hn ha hb
  obtain ⟨S,ss,es,ps⟩ := makeRow G deg e m hm hs adj r cr
  obtain ⟨T,st,et,pt⟩ := makeRow G deg e m hm hs adj s cs
  refine ⟨S,T,ss,st,Subset.antisymm (union_subset ss st) ?_,es,et⟩
  intro x hx
  induction x using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨j,rfl⟩ := e.surjective b
    have h : G.Adj (e i) (e j) := mem_edgeFinset.mp hx
    have ok : (pick r i j || pick s i j) = true := by
      rcases (adj i j).mp h with rfl|rfl|rfl
      · rw [pickNext, pickNext, hr]
      · rw [pickPrev, pickPrev, hr]
      · rw [pickMatch r m hs, pickMatch s m hs, hd]
    rw [Bool.or_eq_true] at ok
    exact mem_union.mpr (ok.imp (ps i j h) (pt i j h))

private theorem cycleUnder {V : Type} {F G : SimpleGraph V} {v : V}
    (h : F ≤ G) (p : F.Walk v v) :
    (p.mapLe h).toSubgraph.verts ⊆ p.toSubgraph.verts := by
  intro x hx
  simpa [Walk.mem_verts_toSubgraph, Walk.mapLe] using hx

private theorem shift (a b : Fin 7) :
    ∃ t : Port ≃ Port, t (.inl 0) = .inl a ∧ t (.inr 0) = .inr b ∧
      (∀ i, t (nxt i) = nxt (t i)) ∧ (∀ i, side (t i) = side i) := by
  refine ⟨Equiv.sumCongr (Equiv.addRight a) (Equiv.addRight b), ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rintro (i|i) <;> simp [nxt, add_right_comm]
  · rintro (i|i) <;> rfl


private theorem allPorts : ∀ i : Port, i ∈ ports := by decide +kernel
end SevenPair

open SevenPair

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro V _ _ G F _ mate rs cyc disjoint cover hF inv fixed sep edges tri deg cut noRows lens
  obtain ⟨⟨u,p⟩,⟨v,q⟩,rfl,hl,hr⟩ :
      ∃ a b : Σ a : V, F.Walk a a, rs = [a,b] ∧ a.2.length = 7 ∧ b.2.length = 7 := by
    cases rs with
    | nil => simp at lens
    | cons a rs =>
      cases rs with
      | nil => simp at lens
      | cons b rs =>
        simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at lens
        exact ⟨a,b,by rw [lens.2.2],lens.1,lens.2.1⟩
  have hp : p.IsCycle := cyc ⟨u,p⟩ (by simp)
  have hq : q.IsCycle := cyc ⟨v,q⟩ (by simp)
  have hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts :=
    (List.pairwise_cons.mp disjoint).1 ⟨v,q⟩ (by simp)
  have hu (x) : x ∈ p.toSubgraph.verts ∨ x ∈ q.toSubgraph.verts := by
    obtain ⟨w,hw,hx⟩ := cover x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact Or.inl hx
    · exact Or.inr hx
  obtain ⟨f,step,shore⟩ := label p q hp hq hl hr hd hu
  have sub : F ≤ G := fun a b h => (edges a b).mpr (.inl h)
  let S := p.toSubgraph.verts
  let D : Set (Sym2 V) := {z | ∃ a b, z = s(a,b) ∧ a ∈ S ∧ b ∉ S ∧ G.Adj a b}
  have bound : 4 ≤ D.ncard :=
    cut S ⟨u,p.mapLe sub,hp.mapLe sub,cycleUnder sub p⟩
      ⟨v,q.mapLe sub,hq.mapLe sub,fun _ hx hy => Set.disjoint_left.mp hd hy (cycleUnder sub q hx)⟩
  have cross : ∃ i j : Fin 7, mate (f (.inl i)) = f (.inr j) := by
    obtain ⟨_,a,b,_,ha,hb,h⟩ := Set.nonempty_of_ncard_ne_zero (show D.ncard ≠ 0 by omega)
    obtain ⟨x,rfl⟩ := f.surjective a
    obtain ⟨y,rfl⟩ := f.surjective b
    have hx := (shore x).mp ha
    have hy := mt (shore y).mpr hb
    rcases x with i|i
    · rcases y with j|j
      · exact (hy rfl).elim
      · refine ⟨i,j,((edges _ _).mp h).resolve_left ?_⟩
        intro hh
        rcases (ringNeighbors F f step hF _ _).mp hh with h1|h1 <;> cases h1
    · cases hx
  obtain ⟨a,b,hab⟩ := cross
  obtain ⟨t,ta,tb,tn,ts⟩ := shift a b
  let e := t.trans f
  have consecutive (i) : F.Adj (e i) (e (nxt i)) := by
    change F.Adj (f (t i)) (f (t (nxt i)))
    rw [tn]
    exact step _
  have sideE (i) : e i ∈ S ↔ side i = true := by
    rw [← ts i]
    exact shore _
  let m (i : Port) := e.symm (mate (e i))
  have em (i) : e (m i) = mate (e i) := e.apply_symm_apply _
  have hm : Function.Involutive m := by
    intro i
    apply e.injective
    rw [em,em,inv]
  have hn (i) : m i ≠ i := fun h => fixed _ ((em i).symm.trans (congrArg e h))
  have hs (i) : m i ≠ nxt i ∧ m i ≠ prv i := by
    rw [← not_or, ← ringNeighbors F e consecutive hF, em]
    exact sep _
  have adj (i j) : G.Adj (e i) (e j) ↔ j = nxt i ∨ j = prv i ∨ j = m i := by
    rw [edges,ringNeighbors F e consecutive hF, ← em,e.injective.eq_iff,or_assoc,(eq_comm : m i = j ↔ j = m i)]
  have ha (i) : allowed i (m i) = true := by
    unfold allowed
    split
    · next hi =>
        subst i
        have eq : m (.inl 0) = .inr 0 := by
          apply e.injective
          rw [em]
          change mate (f (t (.inl 0))) = f (t (.inr 0))
          rw [ta,tb,hab]
        simp [eq]
    · have am := (adj i (m i)).mpr (.inr (.inr rfl))
      have avoid (j : Port) (hj : G.Adj (e i) (e j))
          (k : Port) (hk : G.Adj (e j) (e k)) : m i ≠ k := by
        rintro rfl
        exact (G.isIndepSet_neighborSet_of_triangleFree tri (e j)) hj.symm hk am.ne am
      have forward (x) := (adj x (nxt x)).mpr (.inl rfl)
      have back (x) := (adj x (prv x)).mpr (.inr (.inl rfl))
      simp [ordinary,(hs i).1,(hs i).2,avoid _ (forward i) _ (forward _),avoid _ (back i) _ (back _)]
  have hb : 4 ≤ (crossing m ports).card := by
    let edge (i : Port) := s(e i, e (m i))
    have incl : D ⊆ edge '' (↑(crossing m ports) : Set Port) := by
      rintro z ⟨x,y,rfl,hx,hy,h⟩
      obtain ⟨i,rfl⟩ := e.surjective x
      obtain ⟨j,rfl⟩ := e.surjective y
      have diff : side i ≠ side j := fun hij => hy ((sideE j).mpr (hij ▸ (sideE i).mp hx))
      rcases (adj i j).mp h with rfl|rfl|rfl
      · exact (diff (rot i).2.2.2.1.symm).elim
      · exact (diff (rot i).2.2.2.2.symm).elim
      · have full := allPorts
        exact ⟨i,mem_filter.mpr ⟨List.mem_toFinset.mpr (full i),diff⟩,rfl⟩
    rw [← Set.ncard_coe_finset]
    exact bound.trans ((Set.ncard_le_ncard incl).trans Set.ncard_image_le)
  exact (noRows (twoRows G deg e m hm hn hs adj ha hb)).elim
