import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-!
# A sixteen-point case of Erdős 107

Assume the coloring avoids all four specified cup/cap patterns. Each increasing
triple `(a, b, c)` has Boolean variable number `1 + 256*a + 16*b + c`.
The packet rule, the prescribed colors, and avoidance of the four patterns
then force every clause of `cnf`. The embedded LRAT certificate derives the
empty clause. Lean checks this certificate and applies the soundness theorem
for its checker to the assignment induced by the coloring.
-/

namespace OMA.E107

private abbrev Coloring := Fin 16 → Fin 16 → Fin 16 → Bool
private def assignment (h : Coloring) (i : ℕ) : Bool :=
  h (Fin.ofNat 16 ((i-1)/256)) (Fin.ofNat 16 ((i-1)/16)) (Fin.ofNat 16 (i-1))
private def sat (v : ℕ → Bool) (c : List Int) : Prop := ∃ l ∈ c, v l.natAbs = decide (0 < l)
private abbrev allSat (v : ℕ → Bool) (cs : List (List Int)) := ∀ c ∈ cs, sat v c
private theorem consSat {v c cs} (hc : sat v c) (hs : allSat v cs) : allSat v (c :: cs) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · exact hc
  · exact hs _ hk
private theorem nilSat {v} : allSat v [] := by simp [allSat]
private theorem appendSat {v cs ds} (h : allSat v cs) (g : allSat v ds) : allSat v (cs ++ ds) := by
  intro k hk
  rcases List.mem_append.mp hk with hk | hk
  · exact h _ hk
  · exact g _ hk
private theorem neBool {a b : Bool} (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all
private theorem sat1 {v} {a : Int} (ha : v a.natAbs = decide (0 < a)) : sat v [a] := ⟨a, by simp, ha⟩
private theorem sat3 {v : ℕ → Bool} {a b c : Int} (h : ¬ (v a.natAbs = !(decide (0 < a)) ∧ v b.natAbs = !(decide (0 < b)) ∧ v c.natAbs = !(decide (0 < c)))) : sat v [a, b, c] := by
  by_cases ha : v a.natAbs = decide (0 < a)
  · exact ⟨a, by simp, ha⟩
  by_cases hb : v b.natAbs = decide (0 < b)
  · exact ⟨b, by simp, hb⟩
  by_cases hc : v c.natAbs = decide (0 < c)
  · exact ⟨c, by simp, hc⟩
  exact (h ⟨neBool ha, neBool hb, neBool hc⟩).elim
private theorem sat4 {v : ℕ → Bool} {a b c d : Int} (h : ¬ (v a.natAbs = !(decide (0 < a)) ∧ v b.natAbs = !(decide (0 < b)) ∧ v c.natAbs = !(decide (0 < c)) ∧ v d.natAbs = !(decide (0 < d)))) : sat v [a, b, c, d] := by
  by_cases ha : v a.natAbs = decide (0 < a)
  · exact ⟨a, by simp, ha⟩
  by_cases hb : v b.natAbs = decide (0 < b)
  · exact ⟨b, by simp, hb⟩
  by_cases hc : v c.natAbs = decide (0 < c)
  · exact ⟨c, by simp, hc⟩
  by_cases hd : v d.natAbs = decide (0 < d)
  · exact ⟨d, by simp, hd⟩
  exact (h ⟨neBool ha, neBool hb, neBool hc, neBool hd⟩).elim
private def agrees (p q r s : Bool) : Prop := (p = q ∧ q = r) ∨ (p = q ∧ r = s) ∨ (q = r ∧ r = s)
private theorem invalid0010 {p q r s} (h : agrees p q r s) : ¬ (p = false ∧ q = false ∧ r = true ∧ s = false) := by
  rintro ⟨rfl,rfl,rfl,rfl⟩
  simp [agrees] at h
private theorem invalid0100 {p q r s} (h : agrees p q r s) : ¬ (p = false ∧ q = true ∧ r = false ∧ s = false) := by
  rintro ⟨rfl,rfl,rfl,rfl⟩
  simp [agrees] at h
private theorem invalid0101 {p q r s} (h : agrees p q r s) : ¬ (p = false ∧ q = true ∧ r = false ∧ s = true) := by
  rintro ⟨rfl,rfl,rfl,rfl⟩
  simp [agrees] at h
private theorem invalid0110 {p q r s} (h : agrees p q r s) : ¬ (p = false ∧ q = true ∧ r = true ∧ s = false) := by
  rintro ⟨rfl,rfl,rfl,rfl⟩
  simp [agrees] at h
private theorem invalid1001 {p q r s} (h : agrees p q r s) : ¬ (p = true ∧ q = false ∧ r = false ∧ s = true) := by
  rintro ⟨rfl,rfl,rfl,rfl⟩
  simp [agrees] at h
private theorem invalid1010 {p q r s} (h : agrees p q r s) : ¬ (p = true ∧ q = false ∧ r = true ∧ s = false) := by
  rintro ⟨rfl,rfl,rfl,rfl⟩
  simp [agrees] at h
private theorem invalid1011 {p q r s} (h : agrees p q r s) : ¬ (p = true ∧ q = false ∧ r = true ∧ s = true) := by
  rintro ⟨rfl,rfl,rfl,rfl⟩
  simp [agrees] at h
private theorem invalid1101 {p q r s} (h : agrees p q r s) : ¬ (p = true ∧ q = true ∧ r = false ∧ s = true) := by
  rintro ⟨rfl,rfl,rfl,rfl⟩
  simp [agrees] at h
private structure Context (h : Coloring) : Prop where
  packet : ∀ a b c d, a < b → b < c → c < d → agrees (h a b c) (h a b d) (h a c d) (h b c d)
  cup : ∀ a b c d e, a<b → b<c → c<d → d<e → ¬ (h a b c = true ∧ h b c d = true ∧ h c d e = true)
  cap : ∀ a b c d e f, a<b → b<c → c<d → d<e → e<f → ¬ (h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false)
  two : ∀ a b x y u v, a<x → x<y → y<b → a<u → u<v → v<b → ¬ (h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false)
  one : ∀ a b x u v w, a<x → x<b → a<u → u<v → v<w → w<b → ¬ (h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  f0 : h 6 7 8 = false
  f1 : h 7 8 9 = false
  f2 : h 5 6 7 = true
  f3 : h 8 9 10 = true
  f5 : h 12 13 14 = false
  f6 : h 6 9 11 = true
  f8 : h 1 2 3 = false
  f9 : h 7 8 11 = false
  f11 : h 5 6 9 = false
  f12 : h 7 8 10 = true
  f13 : h 2 5 6 = true
  f14 : h 3 5 6 = true
private def chunk0 : List (List Int) :=
  [[-1657],
   [-1930],
   [1384],
   [2203],
   [-3295],
   [1692],
   [-292],
   [-1932],
   [-1386],
   [1931],
   [599],
   [855]]
private theorem check0 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk0 := by
  unfold chunk0
  refine consSat ?_ ?_
  · exact sat1 ctx.f0
  refine consSat ?_ ?_
  · exact sat1 ctx.f1
  refine consSat ?_ ?_
  · exact sat1 ctx.f2
  refine consSat ?_ ?_
  · exact sat1 ctx.f3
  refine consSat ?_ ?_
  · exact sat1 ctx.f5
  refine consSat ?_ ?_
  · exact sat1 ctx.f6
  refine consSat ?_ ?_
  · exact sat1 ctx.f8
  refine consSat ?_ ?_
  · exact sat1 ctx.f9
  refine consSat ?_ ?_
  · exact sat1 ctx.f11
  refine consSat ?_ ?_
  · exact sat1 ctx.f12
  refine consSat ?_ ?_
  · exact sat1 ctx.f13
  refine consSat ?_ ?_
  · exact sat1 ctx.f14
  exact nilSat
private def chunk1 : List (List Int) :=
  [[20, -22, 54, 310],
   [21, -22, 70, 326],
   [-295, 296, -360, -616],
   [343, -346, 362, 1386],
   [-565, 568, -584, -840],
   [-565, -568, 584, -840],
   [566, -570, 602, 858],
   [566, -570, -602, 858],
   [-567, 568, -616, -872],
   [-568, -571, 635, -891],
   [-599, -600, 616, -1384],
   [838, 842, -858, 1114]]
private theorem check1 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk1 := by
  unfold chunk1
  refine consSat ?_ ?_
  · exact sat4 (invalid0100 (ctx.packet 0 1 3 5 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0100 (ctx.packet 0 1 4 5 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 1 2 6 7 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0100 (ctx.packet 1 5 6 9 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 2 3 4 7 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 2 3 4 7 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0100 (ctx.packet 2 3 5 9 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0110 (ctx.packet 2 3 5 9 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 2 3 6 7 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 2 3 7 10 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 2 5 6 7 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 3 4 5 9 (by decide) (by decide) (by decide)))
  exact nilSat
private def chunk2 : List (List Int) :=
  [[838, -842, -858, 1114],
   [-838, 842, -858, 1114],
   [-839, 840, -872, -1128],
   [839, -842, 874, 1130],
   [839, -842, 874, -1130],
   [840, -841, 889, -1145],
   [-855, -856, 872, -1384],
   [-855, 858, -874, 1386],
   [-858, 860, 924, -1436],
   [-858, -860, 924, -1436],
   [-889, -891, 907, -1931],
   [889, 892, -908, 1932]]
private theorem check2 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk2 := by
  unfold chunk2
  refine consSat ?_ ?_
  · exact sat4 (invalid0110 (ctx.packet 3 4 5 9 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1010 (ctx.packet 3 4 5 9 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 3 4 6 7 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0100 (ctx.packet 3 4 6 9 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0101 (ctx.packet 3 4 6 9 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0101 (ctx.packet 3 4 7 8 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 3 5 6 7 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1010 (ctx.packet 3 5 6 9 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1001 (ctx.packet 3 5 9 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 3 5 9 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 3 7 8 10 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 3 7 8 11 (by decide) (by decide) (by decide)))
  exact nilSat
private def chunk3 : List (List Int) :=
  [[-892, 893, -957, -1981],
   [-906, 908, -924, -2204],
   [-908, 909, -957, -2237],
   [-1111, -1112, 1128, -1384],
   [1111, -1113, 1129, 1385],
   [-1114, 1116, -1180, 1436],
   [-1129, -1131, 1163, -1675],
   [-1130, 1132, -1180, -1692],
   [-1145, 1147, -1163, -1931],
   [-1145, -1147, 1163, -1931],
   [1145, 1148, -1164, 1932],
   [1147, 1148, -1196, 1964]]
private theorem check3 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk3 := by
  unfold chunk3
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 3 7 11 12 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 3 8 9 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 3 8 11 12 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 4 5 6 7 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0100 (ctx.packet 4 5 6 8 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1010 (ctx.packet 4 5 9 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 4 6 8 10 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 4 6 9 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 4 7 8 10 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 4 7 8 10 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 4 7 8 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 4 7 10 11 (by decide) (by decide) (by decide)))
  exact nilSat
private def chunk4 : List (List Int) :=
  [[1180, -1182, 1214, 2494],
   [-1384, 1386, -1402, 1658],
   [1385, -1388, 1420, 1676],
   [1386, -1388, 1436, -1692],
   [1386, 1389, -1437, 1693],
   [1386, 1391, -1439, 1695],
   [1386, -1391, -1439, 1695],
   [1388, 1389, -1469, 1725],
   [1401, 1402, -1418, 1930],
   [1419, 1420, -1452, 2220],
   [1436, 1437, -1469, 2493],
   [1436, -1437, 1469, 2493]]
private theorem check4 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk4 := by
  unfold chunk4
  refine consSat ?_ ?_
  · exact sat4 (invalid0100 (ctx.packet 4 9 11 13 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1010 (ctx.packet 5 6 7 9 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0100 (ctx.packet 5 6 8 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0101 (ctx.packet 5 6 9 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 5 6 9 12 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 5 6 9 14 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0110 (ctx.packet 5 6 9 14 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 5 6 11 12 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 5 7 8 9 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 5 8 10 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 5 9 11 12 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0100 (ctx.packet 5 9 11 12 (by decide) (by decide) (by decide)))
  exact nilSat
private def chunk5 : List (List Int) :=
  [[1436, -1438, 1470, 2494],
   [1436, 1439, -1471, 2495],
   [1486, 1487, -1503, 3295],
   [1657, 1658, -1674, 1930],
   [1657, 1660, -1676, 1932],
   [1658, 1660, -1692, 1948],
   [1659, 1660, -1708, 1964],
   [1674, 1676, -1692, 2204],
   [-1725, -1726, 1742, -3022],
   [-1931, 1932, 1964, -2220],
   [-1931, 1932, -1964, 2220],
   [-1931, 1932, -1964, -2220]]
private theorem check5 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk5 := by
  unfold chunk5
  refine consSat ?_ ?_
  · exact sat4 (invalid0100 (ctx.packet 5 9 11 13 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 5 9 11 14 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 5 12 13 14 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 6 7 8 9 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 6 7 8 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 6 7 9 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 6 7 10 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 6 8 9 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 6 11 12 13 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1001 (ctx.packet 7 8 10 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1010 (ctx.packet 7 8 10 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 7 8 10 11 (by decide) (by decide) (by decide)))
  exact nilSat
private def chunk6 : List (List Int) :=
  [[-1931, 1934, -1966, -2222],
   [-1933, 1934, -1998, 2254],
   [-1933, 1934, -1998, -2254],
   [-1965, 1966, -1998, -2766],
   [-2203, -2204, 2220, -2476],
   [-2204, 2205, -2237, 2493],
   [-2204, 2206, -2238, 2494],
   [-2237, 2238, 2254, -3022],
   [-2237, 2238, -2254, -3022],
   [-2237, -2238, 2254, -3022],
   [-2238, -2239, 2271, -3039],
   [2493, -2494, 2510, -3022]]
private theorem check6 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk6 := by
  unfold chunk6
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 7 8 10 13 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1010 (ctx.packet 7 8 12 13 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 7 8 12 13 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 7 10 12 13 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 8 9 10 11 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1010 (ctx.packet 8 9 11 12 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1010 (ctx.packet 8 9 11 13 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1001 (ctx.packet 8 11 12 13 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1011 (ctx.packet 8 11 12 13 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 8 11 12 13 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 8 11 13 14 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0101 (ctx.packet 9 11 12 13 (by decide) (by decide) (by decide)))
  exact nilSat
private def chunk7 : List (List Int) :=
  [[2494, -2495, 2527, 3039],
   [-2749, -2750, 2766, -3022],
   [-2750, -2751, 2783, -3039],
   [-2750, -2752, 2784, -3040],
   [2766, 2767, -2783, 3295],
   [2767, 2768, -2800, 3312],
   [3022, 3023, -3039, 3295],
   [3022, -3023, 3039, 3295],
   [-3022, 3023, -3039, 3295],
   [3022, 3024, -3040, 3296],
   [-3022, 3024, 3040, -3296],
   [-3022, -3024, 3040, -3296]]
private theorem check7 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk7 := by
  unfold chunk7
  refine consSat ?_ ?_
  · exact sat4 (invalid0100 (ctx.packet 9 11 13 14 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 10 11 12 13 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 10 11 13 14 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 10 11 13 15 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 10 12 13 14 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 10 12 14 15 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 11 12 13 14 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0100 (ctx.packet 11 12 13 14 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1010 (ctx.packet 11 12 13 14 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 11 12 13 15 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1001 (ctx.packet 11 12 13 15 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid1101 (ctx.packet 11 12 13 15 (by decide) (by decide) (by decide)))
  exact nilSat
private def chunk8 : List (List Int) :=
  [[3023, 3024, -3056, 3312],
   [3039, 3040, -3056, 3568],
   [3295, 3296, -3312, 3568],
   [3295, -3296, 3312, -3568],
   [-19, -293, -584],
   [-19, -293, -585],
   [-19, -293, -587],
   [-19, -295, -616],
   [-19, -296, -635],
   [-19, -297, -651],
   [-20, -309, -840],
   [-21, -328, -1147]]
private theorem check8 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk8 := by
  unfold chunk8
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 11 12 14 15 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 11 13 14 15 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0010 (ctx.packet 12 13 14 15 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat4 (invalid0101 (ctx.packet 12 13 14 15 (by decide) (by decide) (by decide)))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 1 2 4 8 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 1 2 4 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 1 2 6 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 1 2 7 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 1 2 8 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 1 3 4 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 1 4 7 10 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk9 : List (List Int) :=
  [[-22, -343, -1384],
   [-36, -565, -840],
   [-36, -565, -843],
   [-36, -567, -872],
   [-36, -569, -907],
   [-38, -599, -1384],
   [-54, -855, -1384],
   [-70, -1111, -1384],
   [-293, -585, -1163],
   [-294, -599, -1384],
   [-295, -617, -1675],
   [-296, -633, -1931]]
private theorem check9 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk9 := by
  unfold chunk9
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 1 5 6 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 2 3 4 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 2 3 4 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 2 3 6 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 2 3 8 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 2 5 6 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 0 4 5 6 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 1 2 4 8 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 1 2 5 6 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 1 2 6 8 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 1 2 7 8 10 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk10 : List (List Int) :=
  [[-310, -855, -1384],
   [-377, -1931, -2222],
   [-565, -839, -1128],
   [-565, -840, -1147],
   [-565, -841, -1163],
   [-565, -841, -1166],
   [-565, -843, -1198],
   [-566, -855, -1384],
   [-567, -873, -1675],
   [-567, -873, -1677],
   [-567, -873, -1678],
   [-568, -889, -1931]]
private theorem check10 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk10 := by
  unfold chunk10
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 1 7 8 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 4 6 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 4 7 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 4 8 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 4 8 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 4 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 6 8 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 6 8 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 6 8 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 7 8 10 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk11 : List (List Int) :=
  [[-568, -891, -1966],
   [-568, -892, -1981],
   [-569, -907, -2222],
   [-569, -907, -2223],
   [-582, -1111, -1384],
   [-583, -1129, -1675],
   [-583, -1129, -1678],
   [-583, -1131, -1709],
   [-583, -1131, -1710],
   [-583, -1131, -1711],
   [-583, -1132, -1725],
   [-583, -1133, -1742]]
private theorem check11 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk11 := by
  unfold chunk11
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 7 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 7 11 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 8 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 3 8 10 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 6 8 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 6 8 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 6 10 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 6 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 6 10 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 6 11 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 6 12 13 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk12 : List (List Int) :=
  [[-583, -1134, -1759],
   [-584, -1145, -1931],
   [-585, -1163, -2222],
   [-585, -1165, -2254],
   [-585, -1166, -2271],
   [-587, -1197, -2766],
   [-599, -1384, -1658],
   [-599, -1384, -1659],
   [-599, -1384, -1660],
   [-599, -1384, -1661],
   [-599, -1384, -1662],
   [-599, -1385, -1675]]
private theorem check12 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk12 := by
  unfold chunk12
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 6 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 7 8 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 8 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 8 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 8 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 4 10 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 6 7 9 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 6 7 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 6 7 11 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 6 7 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 6 7 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 6 8 10 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk13 : List (List Int) :=
  [[-599, -1385, -1677],
   [-599, -1385, -1678],
   [-599, -1387, -1709],
   [-599, -1387, -1710],
   [-599, -1388, -1725],
   [-599, -1389, -1742],
   [-602, -1436, -2493],
   [-605, -1487, -3312],
   [-617, -1675, -2221],
   [-617, -1675, -2222],
   [-617, -1677, -2254],
   [-617, -1678, -2271]]
private theorem check13 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk13 := by
  unfold chunk13
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 6 8 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 6 8 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 6 10 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 6 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 6 11 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 6 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 9 11 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 5 12 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 6 8 10 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 6 8 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 6 8 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 6 8 13 14 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk14 : List (List Int) :=
  [[-618, -1692, -2494],
   [-633, -1931, -2221],
   [-633, -1931, -2222],
   [-633, -1931, -2223],
   [-633, -1933, -2254],
   [-652, -2237, -3022],
   [-838, -1111, -1384],
   [-839, -1129, -1675],
   [-839, -1129, -1678],
   [-840, -1145, -1931],
   [-840, -1147, -1965],
   [-840, -1147, -1966]]
private theorem check14 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk14 := by
  unfold chunk14
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 6 9 11 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 7 8 10 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 7 8 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 7 8 10 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 7 8 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 2 8 11 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 4 6 8 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 4 6 8 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 4 7 8 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 4 7 10 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 4 7 10 13 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk15 : List (List Int) :=
  [[-841, -1163, -2222],
   [-842, -1181, -2510],
   [-844, -1214, -3039],
   [-855, -1385, -1675],
   [-856, -1401, -1931],
   [-856, -1403, -1965],
   [-857, -1419, -2221],
   [-857, -1419, -2222],
   [-857, -1420, -2237],
   [-857, -1420, -2238],
   [-858, -1435, -2477],
   [-858, -1436, -2494]]
private theorem check15 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk15 := by
  unfold chunk15
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 4 8 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 4 9 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 4 11 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 6 8 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 7 8 10 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 7 10 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 8 10 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 8 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 8 11 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 8 11 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 9 10 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 9 11 13 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk16 : List (List Int) :=
  [[-858, -1437, -2510],
   [-860, -1469, -3022],
   [-860, -1469, -3024],
   [-860, -1470, -3039],
   [-873, -1675, -2221],
   [-873, -1675, -2222],
   [-873, -1677, -2254],
   [-873, -1678, -2271],
   [-874, -1692, -2493],
   [-874, -1692, -2494],
   [-876, -1726, -3039],
   [-889, -1931, -2221]]
private theorem check16 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk16 := by
  unfold chunk16
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 9 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 11 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 11 12 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 5 11 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 6 8 10 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 6 8 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 6 8 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 6 8 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 6 9 11 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 6 9 11 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 6 11 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 7 8 10 12 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk17 : List (List Int) :=
  [[-889, -1931, -2222],
   [-889, -1931, -2224],
   [-889, -1933, -2254],
   [-891, -1965, -2766],
   [-891, -1966, -2783],
   [-893, -1998, -3296],
   [-908, -2237, -3022],
   [-908, -2238, -3039],
   [-908, -2238, -3040],
   [-909, -2254, -3296],
   [-1114, -1436, -2493],
   [-1116, -1471, -3056]]
private theorem check17 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk17 := by
  unfold chunk17
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 7 8 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 7 8 10 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 7 8 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 7 10 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 7 10 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 7 12 13 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 8 11 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 8 11 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 8 11 13 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 3 8 12 13 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 5 9 11 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 5 11 14 15 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk18 : List (List Int) :=
  [[-1129, -1675, -2221],
   [-1129, -1675, -2222],
   [-1129, -1677, -2254],
   [-1129, -1678, -2271],
   [-1130, -1692, -2494],
   [-1130, -1694, -2527],
   [-1132, -1725, -3022],
   [-1145, -1931, -2221],
   [-1145, -1931, -2222],
   [-1145, -1931, -2223],
   [-1145, -1933, -2254],
   [-1145, -1934, -2271]]
private theorem check18 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk18 := by
  unfold chunk18
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 6 8 10 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 6 8 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 6 8 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 6 8 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 6 9 11 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 6 9 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 6 11 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 7 8 10 12 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 7 8 10 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 7 8 10 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 7 8 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 7 8 13 14 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk19 : List (List Int) :=
  [[-1147, -1965, -2766],
   [-1147, -1965, -2768],
   [-1147, -1966, -2783],
   [-1147, -1966, -2784],
   [-1147, -1967, -2800],
   [-1149, -1998, -3296],
   [-1150, -2015, -3568],
   [-1164, -2237, -3022],
   [-1164, -2238, -3039],
   [-1197, -2766, -3296],
   [-1198, -2783, -3568],
   [-1692, -2493, -3022]]
private theorem check19 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk19 := by
  unfold chunk19
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 7 10 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 7 10 12 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 7 10 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 7 10 13 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 7 10 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 7 12 13 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 7 13 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 8 11 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 8 11 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 10 12 13 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 4 10 13 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 6 9 11 12 13 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk20 : List (List Int) :=
  [[-1692, -2493, -3023],
   [-1692, -2493, -3024],
   [-1692, -2494, -3039],
   [-1692, -2494, -3040],
   [-1692, -2495, -3056],
   [-1931, -2221, -2766],
   [-1931, -2221, -2767],
   [-1931, -2221, -2768],
   [-1931, -2222, -2783],
   [-1931, -2222, -2784],
   [-1931, -2223, -2800],
   [-1933, -2254, -3296]]
private theorem check20 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk20 := by
  unfold chunk20
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 6 9 11 12 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 6 9 11 12 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 6 9 11 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 6 9 11 13 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 6 9 11 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 7 8 10 12 13 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 7 8 10 12 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 7 8 10 12 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 7 8 10 13 14 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 7 8 10 13 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 7 8 10 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 7 8 12 13 15 (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk21 : List (List Int) :=
  [[-1933, -2255, -3312],
   [-1934, -2271, -3568],
   [-1965, -2766, -3296],
   [-1966, -2783, -3568],
   [-2205, -2510, -3296],
   [-2205, -2511, -3312],
   [-2206, -2527, -3568],
   [-2237, -3022, -3296],
   [-2237, -3023, -3312],
   [-2238, -3039, -3568],
   [-2749, -3023, -3312],
   [19, 292, 565, 838]]
private theorem check21 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk21 := by
  unfold chunk21
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 7 8 12 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 7 8 13 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 7 10 12 13 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 7 10 13 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 8 9 12 13 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 8 9 12 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 8 9 13 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 8 11 12 13 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 8 11 12 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 8 11 13 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat3 (ctx.cup 10 11 12 14 15 (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk22 : List (List Int) :=
  [[19, 292, 566, 858],
   [19, 292, 566, 860],
   [19, 292, 566, 861],
   [19, 292, 566, 863],
   [19, 292, 566, 864],
   [20, 317, 975, 3312],
   [21, 326, 1111, 1386],
   [21, 330, 1179, 2476],
   [21, 330, 1180, 2493],
   [21, 330, 1180, 2495],
   [21, 330, 1180, 2496],
   [21, 333, 1231, 3312]]
private theorem check22 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk22 := by
  unfold chunk22
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 2 3 5 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 2 3 5 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 2 3 5 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 2 3 5 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 2 3 5 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 3 12 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 4 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 4 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 4 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 4 9 11 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 4 9 11 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 4 12 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk23 : List (List Int) :=
  [[22, 343, 1386, 1693],
   [22, 343, 1386, 1695],
   [22, 346, 1435, 2476],
   [22, 346, 1436, 2493],
   [22, 346, 1436, 2495],
   [22, 346, 1436, 2496],
   [22, 349, 1487, 3312],
   [26, 412, 2493, 3023],
   [26, 412, 2493, 3024],
   [26, 412, 2495, 3056],
   [26, 413, 2510, 3295],
   [26, 413, 2511, 3312]]
private theorem check23 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk23 := by
  unfold chunk23
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 5 6 9 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 5 6 9 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 5 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 5 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 5 9 11 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 5 9 11 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 5 12 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 9 11 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 9 11 12 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 9 11 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 9 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 9 12 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk24 : List (List Int) :=
  [[28, 445, 3022, 3295],
   [29, 462, 3295, 3568],
   [36, 565, 838, 1119],
   [36, 565, 841, 1162],
   [38, 600, 1401, 1930],
   [38, 602, 1436, 2493],
   [38, 605, 1486, 3295],
   [54, 858, 1436, 2495],
   [70, 1111, 1385, 1674],
   [70, 1112, 1401, 1930],
   [70, 1114, 1436, 2493],
   [70, 1114, 1436, 2495]]
private theorem check24 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk24 := by
  unfold chunk24
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 1 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 2 3 4 5 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 2 3 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 2 5 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 2 5 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 2 5 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 3 5 9 11 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 4 5 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 4 5 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 4 5 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 4 5 9 11 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk25 : List (List Int) :=
  [[74, 1181, 2510, 3295],
   [90, 1436, 2493, 3023],
   [90, 1436, 2493, 3024],
   [90, 1436, 2494, 3039],
   [90, 1436, 2495, 3056],
   [90, 1437, 2511, 3312],
   [93, 1486, 3295, 3568],
   [156, 2493, 3022, 3295],
   [157, 2510, 3295, 3568],
   [189, 3022, 3295, 3568],
   [292, 565, 838, 1114],
   [292, 565, 838, 1116]]
private theorem check25 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk25 := by
  unfold chunk25
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 4 9 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 5 9 11 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 5 9 11 12 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 5 9 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 5 9 11 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 5 9 12 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 5 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 9 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 9 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 0 11 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 4 5 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 4 5 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk26 : List (List Int) :=
  [[292, 565, 838, 1117],
   [292, 565, 838, 1119],
   [292, 565, 838, 1120],
   [292, 565, 839, 1130],
   [292, 565, 842, 1180],
   [292, 565, 842, 1183],
   [292, 565, 844, 1213],
   [292, 566, 856, 1402],
   [292, 566, 857, 1418],
   [292, 566, 858, 1436],
   [292, 566, 858, 1437],
   [292, 566, 858, 1438]]
private theorem check26 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk26 := by
  unfold chunk26
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 4 5 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 4 5 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 4 5 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 4 9 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 4 9 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 4 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 9 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 9 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 9 13 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk27 : List (List Int) :=
  [[292, 566, 858, 1439],
   [292, 566, 858, 1440],
   [292, 566, 859, 1452],
   [292, 566, 860, 1469],
   [292, 566, 860, 1471],
   [292, 566, 860, 1472],
   [292, 566, 861, 1487],
   [292, 566, 861, 1488],
   [292, 566, 862, 1503],
   [292, 566, 863, 1520],
   [292, 567, 873, 1674],
   [292, 567, 873, 1676]]
private theorem check27 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk27 := by
  unfold chunk27
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 9 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 9 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 10 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 11 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 11 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 12 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 5 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 6 8 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk28 : List (List Int) :=
  [[292, 567, 874, 1693],
   [292, 567, 874, 1694],
   [292, 567, 874, 1695],
   [292, 567, 876, 1725],
   [292, 568, 889, 1930],
   [292, 568, 891, 1964],
   [292, 569, 908, 2237],
   [292, 570, 924, 2493],
   [292, 570, 924, 2495],
   [292, 570, 924, 2496],
   [292, 570, 927, 2544],
   [293, 583, 1129, 1674]]
private theorem check28 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk28 := by
  unfold chunk28
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 6 9 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 6 9 13 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 6 9 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 6 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 8 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 9 11 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 9 11 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 3 9 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 4 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk29 : List (List Int) :=
  [[293, 583, 1130, 1693],
   [294, 602, 1436, 2495],
   [295, 618, 1693, 2511],
   [295, 618, 1695, 2544],
   [298, 668, 2493, 3023],
   [309, 839, 1130, 1693],
   [309, 839, 1130, 1695],
   [314, 924, 2494, 3039],
   [317, 974, 3295, 3568],
   [326, 1111, 1385, 1674],
   [326, 1111, 1386, 1693],
   [326, 1111, 1386, 1695]]
private theorem check29 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk29 := by
  unfold chunk29
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 4 6 9 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 5 9 11 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 6 9 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 6 9 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 2 9 11 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 3 4 6 9 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 3 4 6 9 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 3 9 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 3 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 5 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 5 6 9 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 5 6 9 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk30 : List (List Int) :=
  [[326, 1111, 1388, 1725],
   [326, 1114, 1436, 2493],
   [330, 1180, 2493, 3023],
   [330, 1180, 2493, 3024],
   [330, 1180, 2494, 3039],
   [330, 1180, 2495, 3056],
   [330, 1181, 2510, 3295],
   [330, 1181, 2511, 3312],
   [332, 1213, 3022, 3295],
   [333, 1230, 3295, 3568],
   [343, 1385, 1675, 2220],
   [343, 1385, 1676, 2237]]
private theorem check30 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk30 := by
  unfold chunk30
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 5 6 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 5 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 9 11 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 9 11 12 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 9 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 9 11 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 9 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 9 12 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 4 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 6 8 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk31 : List (List Int) :=
  [[343, 1385, 1676, 2239],
   [343, 1385, 1677, 2255],
   [343, 1386, 1693, 2511],
   [343, 1386, 1693, 2512],
   [343, 1386, 1694, 2527],
   [343, 1386, 1695, 2544],
   [343, 1388, 1725, 3023],
   [343, 1388, 1726, 3039],
   [343, 1389, 1742, 3295],
   [343, 1389, 1743, 3312],
   [344, 1401, 1932, 2237],
   [346, 1435, 2476, 2752]]
private theorem check31 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk31 := by
  unfold chunk31
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 6 8 11 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 6 8 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 6 9 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 6 9 12 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 6 9 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 6 9 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 6 11 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 6 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 6 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 6 12 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 7 8 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 9 10 11 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk32 : List (List Int) :=
  [[346, 1436, 2493, 3023],
   [346, 1436, 2493, 3024],
   [346, 1436, 2494, 3039],
   [346, 1436, 2495, 3056],
   [346, 1437, 2511, 3312],
   [348, 1469, 3022, 3295],
   [349, 1486, 3295, 3568],
   [412, 2493, 3022, 3295],
   [412, 2493, 3023, 3312],
   [413, 2510, 3295, 3568],
   [445, 3022, 3295, 3568],
   [838, 1112, 1401, 1930]]
private theorem check32 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk32 := by
  unfold chunk32
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 9 11 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 9 11 12 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 9 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 9 11 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 9 12 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 5 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 9 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 9 11 12 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 9 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 1 11 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 3 4 5 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk33 : List (List Int) :=
  [[839, 1132, 1726, 3039],
   [1111, 1385, 1675, 2220],
   [1111, 1385, 1676, 2237],
   [1111, 1385, 1676, 2239],
   [1111, 1385, 1677, 2255],
   [1111, 1387, 1708, 2749],
   [1111, 1387, 1708, 2751],
   [1111, 1387, 1708, 2752],
   [1112, 1401, 1932, 2237],
   [1114, 1436, 2493, 3023],
   [1114, 1436, 2493, 3024],
   [1114, 1436, 2494, 3039]]
private theorem check33 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk33 := by
  unfold chunk33
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 3 4 6 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 6 8 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 6 8 11 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 6 8 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 6 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 6 10 11 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 6 10 11 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 7 8 11 12 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 9 11 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 9 11 12 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 9 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk34 : List (List Int) :=
  [[1114, 1436, 2495, 3056],
   [1114, 1437, 2511, 3312],
   [1114, 1438, 2527, 3568],
   [1117, 1486, 3295, 3568],
   [1163, 2221, 2766, 3295],
   [1180, 2493, 3022, 3295],
   [1213, 3022, 3295, 3568],
   [1385, 1675, 2220, 2752],
   [1386, 1693, 2510, 3295],
   [1388, 1725, 3022, 3295],
   [1401, 1932, 2237, 3022],
   [1401, 1932, 2237, 3023]]
private theorem check34 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk34 := by
  unfold chunk34
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 9 11 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 9 12 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 9 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 5 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 8 10 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 9 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 4 11 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 6 8 10 11 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 6 9 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 6 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 7 8 11 12 13 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 7 8 11 12 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk35 : List (List Int) :=
  [[1401, 1932, 2238, 3039],
   [1401, 1932, 2239, 3056],
   [1401, 1933, 2254, 3295],
   [1436, 2493, 3022, 3295],
   [1436, 2493, 3023, 3312],
   [1436, 2494, 3039, 3568],
   [1437, 2510, 3295, 3568],
   [1453, 2766, 3295, 3568],
   [1469, 3022, 3295, 3568],
   [1660, 1981, 3022, 3295],
   [1675, 2221, 2766, 3295],
   [2221, 2766, 3295, 3568]]
private theorem check35 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk35 := by
  unfold chunk35
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 7 8 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 7 8 11 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 7 8 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 9 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 9 11 12 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 9 11 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 9 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 10 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 5 11 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 6 7 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 6 8 10 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 8 10 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk36 : List (List Int) :=
  [[2493, 3022, 3295, 3568],
   [-21, -326, 36, 566],
   [-22, 36, 565, 838],
   [-70, 19, 292, 566],
   [-21, -328, 36, 568],
   [-22, -344, 36, 568],
   [-53, -840, 19, 296],
   [-70, -1112, 36, 568],
   [-26, 22, 343, 1386],
   [-26, 36, 566, 858],
   [-26, 70, 1111, 1386],
   [-74, 22, 343, 1386]]
private theorem check36 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk36 := by
  unfold chunk36
  refine consSat ?_ ?_
  · exact sat4 (ctx.cap 9 11 12 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 0 5 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 5 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 5 4 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 0 7 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 0 7 1 5 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 0 7 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 0 7 4 5 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 9 1 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 9 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 9 1 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 9 4 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk37 : List (List Int) :=
  [[-90, 19, 292, 570],
   [-90, 19, 295, 618],
   [-90, 20, 311, 874],
   [-90, 36, 567, 874],
   [-90, 53, 839, 1130],
   [-28, 36, 570, 924],
   [-156, 22, 343, 1388],
   [-156, 38, 601, 1420],
   [-29, 36, 566, 861],
   [-29, 90, 1436, 2493],
   [-93, 19, 292, 573],
   [-93, 36, 565, 845]]
private theorem check37 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk37 := by
  unfold chunk37
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 9 5 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 9 5 1 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 9 5 1 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 9 5 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 9 5 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 11 1 2 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 11 9 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 11 9 2 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 12 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 12 1 5 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 12 5 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 12 5 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk38 : List (List Int) :=
  [[-93, 90, 1436, 2493],
   [-157, 26, 412, 2493],
   [-189, 21, 330, 1181],
   [-189, 22, 346, 1437],
   [-326, -1112, 292, 568],
   [-343, -1384, 292, 568],
   [-343, -1384, 293, 584],
   [-343, -1385, 292, 569],
   [-343, -1385, 293, 585],
   [-298, 292, 566, 858],
   [-314, 292, 566, 858],
   [-330, 292, 566, 858]]
private theorem check38 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk38 := by
  unfold chunk38
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 12 5 5 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 12 9 1 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 12 11 1 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 0 12 11 1 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 1 7 4 5 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 1 7 5 6 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 1 7 5 6 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 1 8 5 6 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 1 8 5 6 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 2 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 3 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 4 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk39 : List (List Int) :=
  [[-330, 292, 567, 874],
   [-330, 292, 569, 906],
   [-330, 295, 617, 1674],
   [-330, 344, 1401, 1930],
   [-346, 292, 565, 842],
   [-346, 292, 567, 874],
   [-346, 292, 569, 906],
   [-346, 293, 583, 1130],
   [-346, 293, 585, 1162],
   [-346, 295, 617, 1674],
   [-346, 309, 839, 1130],
   [-346, 360, 1657, 1930]]
private theorem check39 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk39 := by
  unfold chunk39
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 4 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 4 2 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 4 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 4 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 5 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 5 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 5 2 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 5 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 5 2 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 5 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 5 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 9 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk40 : List (List Int) :=
  [[-312, -891, 292, 571],
   [-295, -620, 377, 1932],
   [-311, -876, 297, 652],
   [-362, -1692, 343, 1388],
   [-332, 295, 617, 1676],
   [-348, 295, 617, 1676],
   [-412, 292, 566, 860],
   [-412, 292, 567, 876],
   [-412, 292, 568, 892],
   [-412, 292, 569, 908],
   [-412, 293, 582, 1116],
   [-412, 293, 583, 1132]]
private theorem check40 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk40 := by
  unfold chunk40
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 1 10 3 7 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 1 11 2 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 1 11 3 6 2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 1 11 6 9 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 4 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 5 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 2 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 2 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk41 : List (List Int) :=
  [[-412, 293, 585, 1164],
   [-412, 293, 587, 1196],
   [-412, 295, 617, 1676],
   [-412, 296, 633, 1932],
   [-412, 312, 889, 1932],
   [-412, 326, 1111, 1388],
   [-412, 328, 1145, 1932],
   [-412, 343, 1385, 1676],
   [-412, 344, 1401, 1932],
   [-317, 292, 566, 861],
   [-333, 292, 566, 861],
   [-333, 295, 618, 1693]]
private theorem check41 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk41 := by
  unfold chunk41
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 2 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 2 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 11 9 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 3 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 4 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 4 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk42 : List (List Int) :=
  [[-333, 330, 1180, 2493],
   [-333, 343, 1388, 1725],
   [-349, 295, 618, 1693],
   [-349, 295, 620, 1725],
   [-349, 346, 1436, 2493],
   [-413, 292, 566, 861],
   [-413, 293, 582, 1117],
   [-413, 293, 583, 1133],
   [-413, 295, 620, 1725],
   [-413, 298, 668, 2493],
   [-413, 328, 1145, 1933],
   [-413, 343, 1388, 1725]]
private theorem check42 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk42 := by
  unfold chunk42
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 4 4 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 4 5 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 5 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 5 2 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 5 5 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 9 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 9 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 9 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 9 2 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 9 2 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 9 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 9 5 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk43 : List (List Int) :=
  [[-413, 344, 1401, 1933],
   [-445, 292, 566, 861],
   [-445, 343, 1385, 1677],
   [-462, 295, 618, 1694],
   [-462, 343, 1385, 1678],
   [-462, 346, 1436, 2494],
   [-599, -1384, 565, 840],
   [-599, -1385, 584, 1145],
   [-565, -842, 633, 1930],
   [-602, 584, 1145, 1930],
   [-567, -876, 585, 1164],
   [-567, -876, 633, 1932]]
private theorem check43 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk43 := by
  unfold chunk43
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 9 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 11 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 12 11 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 13 12 2 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 13 12 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 1 13 12 5 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 7 5 6 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 8 5 6 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 9 3 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 2 9 5 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 11 3 6 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 11 3 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk44 : List (List Int) :=
  [[-567, -876, 651, 2220],
   [-570, -924, 585, 1164],
   [-570, -924, 633, 1932],
   [-583, -1132, 569, 908],
   [-583, -1132, 633, 1932],
   [-599, -1388, 569, 908],
   [-599, -1388, 633, 1932],
   [-618, -1692, 585, 1164],
   [-618, -1692, 633, 1932],
   [-668, 584, 1147, 1964],
   [-570, -925, 620, 1725],
   [-601, -1421, 584, 1149]]
private theorem check44 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk44 := by
  unfold chunk44
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 11 3 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 11 3 9 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 11 3 9 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 11 4 6 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 11 4 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 11 5 6 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 11 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 11 6 9 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 11 6 9 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 2 11 9 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 12 3 9 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 12 5 8 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk45 : List (List Int) :=
  [[-573, -974, 617, 1678],
   [-573, -974, 633, 1934],
   [-620, -1726, 587, 1198],
   [-633, -1934, 587, 1198],
   [-855, -1385, 840, 1145],
   [-838, -1114, 889, 1930],
   [-858, 838, 1111, 1386],
   [-858, 839, 1129, 1674],
   [-858, 840, 1145, 1930],
   [-857, -1419, 840, 1147],
   [-840, -1148, 889, 1932],
   [-842, -1180, 889, 1932]]
private theorem check45 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk45 := by
  unfold chunk45
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 13 3 12 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 13 3 12 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 13 6 11 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 2 13 7 8 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 8 5 6 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 9 4 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 9 5 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 9 5 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 9 5 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 10 5 8 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 11 4 7 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 11 4 9 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk46 : List (List Int) :=
  [[-855, -1388, 841, 1164],
   [-855, -1388, 889, 1932],
   [-858, -1436, 841, 1164],
   [-858, -1436, 889, 1932],
   [-858, -1436, 891, 1964],
   [-874, -1692, 841, 1164],
   [-874, -1692, 889, 1932],
   [-906, -2204, 889, 1932],
   [-860, 839, 1131, 1708],
   [-860, 840, 1147, 1964],
   [-860, 841, 1163, 2220],
   [-860, 873, 1675, 2220]]
private theorem check46 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk46 := by
  unfold chunk46
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 11 5 6 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 11 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 11 5 9 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 11 5 9 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 11 5 9 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 11 6 9 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 11 6 9 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 11 8 9 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 11 5 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 11 5 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 11 5 4 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 11 5 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk47 : List (List Int) :=
  [[-924, 839, 1129, 1676],
   [-924, 839, 1131, 1708],
   [-924, 840, 1145, 1932],
   [-924, 840, 1147, 1964],
   [-855, -1389, 874, 1693],
   [-855, -1389, 907, 2221],
   [-859, -1453, 839, 1133],
   [-860, -1469, 840, 1149],
   [-860, -1469, 843, 1197],
   [-860, -1469, 873, 1677],
   [-860, -1469, 889, 1933],
   [-860, -1469, 891, 1965]]
private theorem check47 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk47 := by
  unfold chunk47
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 11 9 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 11 9 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 11 9 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 11 9 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 12 5 6 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 12 5 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 12 5 10 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 12 5 11 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 12 5 11 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 12 5 11 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 12 5 11 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 12 5 11 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk48 : List (List Int) :=
  [[-860, -1469, 907, 2221],
   [-889, -1933, 843, 1197],
   [-861, 839, 1130, 1693],
   [-861, 839, 1132, 1725],
   [-861, 842, 1180, 2493],
   [-861, 889, 1930, 2205],
   [-861, 889, 1932, 2237],
   [-845, -1230, 873, 1678],
   [-845, -1230, 874, 1694],
   [-845, -1230, 907, 2222],
   [-861, -1486, 839, 1134],
   [-861, -1486, 840, 1150]]
private theorem check48 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk48 := by
  unfold chunk48
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 12 5 11 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 12 7 8 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 12 5 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 12 5 4 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 12 5 4 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 12 5 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 12 5 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 4 12 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 4 12 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 4 12 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 5 12 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 5 12 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk49 : List (List Int) :=
  [[-861, -1486, 841, 1166],
   [-861, -1486, 873, 1678],
   [-861, -1486, 874, 1694],
   [-861, -1486, 889, 1934],
   [-861, -1486, 907, 2222],
   [-874, -1694, 843, 1198],
   [-876, -1726, 843, 1198],
   [-908, -2238, 957, 3022],
   [-862, 889, 1932, 2238],
   [-974, 839, 1130, 1694],
   [-974, 839, 1132, 1726],
   [-863, 839, 1130, 1695]]
private theorem check49 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk49 := by
  unfold chunk49
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 5 12 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 5 12 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 5 12 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 5 12 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 5 12 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 6 9 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 6 11 4 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 3 13 8 11 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 13 5 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 13 12 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 13 12 4 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 14 5 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk50 : List (List Int) :=
  [[-863, 873, 1677, 2255],
   [-863, 876, 1725, 3023],
   [-863, 876, 1726, 3039],
   [-863, 889, 1932, 2239],
   [-863, 924, 2493, 3023],
   [-863, 924, 2494, 3039],
   [-927, 839, 1133, 1743],
   [-975, 839, 1132, 1727],
   [-864, 891, 1964, 2752],
   [-864, 924, 2493, 3024],
   [-864, 924, 2495, 3056],
   [-864, 925, 2511, 3312]]
private theorem check50 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk50 := by
  unfold chunk50
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 14 5 6 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 14 5 6 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 14 5 6 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 14 5 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 14 5 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 14 5 9 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 14 9 4 6 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 14 12 4 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 15 5 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 15 5 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 15 5 9 11 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 15 5 9 12 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk51 : List (List Int) :=
  [[-864, 974, 3295, 3568],
   [-1114, 1128, 1657, 1930],
   [-1145, -1931, 1128, 1659],
   [-1114, -1436, 1145, 1932],
   [-1114, -1436, 1147, 1964],
   [-1130, -1692, 1145, 1932],
   [-1130, -1692, 1163, 2220],
   [-1162, -2204, 1145, 1932],
   [-1116, 1129, 1675, 2220],
   [-1180, 1111, 1385, 1676],
   [-1180, 1111, 1387, 1708],
   [-1180, 1112, 1401, 1932]]
private theorem check51 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk51 := by
  unfold chunk51
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 3 15 5 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 9 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 10 7 8 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 11 5 9 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 11 5 9 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 11 6 9 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 11 6 9 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 11 8 9 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 11 5 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 11 9 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 11 9 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 11 9 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk52 : List (List Int) :=
  [[-1180, 1128, 1657, 1932],
   [-1111, -1389, 1147, 1965],
   [-1116, -1469, 1129, 1677],
   [-1116, -1469, 1147, 1965],
   [-1116, -1469, 1163, 2221],
   [-1179, -2477, 1111, 1389],
   [-1117, 1114, 1436, 2493],
   [-1117, 1145, 1932, 2237],
   [-1117, 1147, 1964, 2749],
   [-1181, 1111, 1388, 1725],
   [-1181, 1112, 1401, 1933],
   [-1213, 1111, 1385, 1677]]
private theorem check52 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk52 := by
  unfold chunk52
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 11 9 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 12 5 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 12 5 11 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 12 5 11 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 12 5 11 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 12 9 10 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 12 5 5 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 12 5 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 12 5 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 12 9 5 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 12 9 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 12 11 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk53 : List (List Int) :=
  [[-1213, 1113, 1419, 2221],
   [-1117, -1486, 1129, 1678],
   [-1117, -1486, 1132, 1726],
   [-1117, -1486, 1163, 2222],
   [-1117, -1486, 1180, 2494],
   [-1132, -1726, 1147, 1966],
   [-1181, -2510, 1128, 1662],
   [-1213, -3022, 1180, 2494],
   [-1230, 1111, 1385, 1678],
   [-1230, 1111, 1388, 1726],
   [-1230, 1114, 1436, 2494],
   [-1114, -1439, 1180, 2495]]
private theorem check53 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk53 := by
  unfold chunk53
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 12 11 5 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 13 5 12 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 13 5 12 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 13 5 12 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 13 5 12 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 13 6 11 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 13 9 12 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 13 11 12 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 13 12 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 13 12 5 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 13 12 5 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 14 5 9 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk54 : List (List Int) :=
  [[-1117, -1487, 1180, 2495],
   [-1131, -1711, 1166, 2271],
   [-1132, -1727, 1165, 2255],
   [-1132, -1727, 1198, 2783],
   [-1133, -1743, 1166, 2271],
   [-1119, 1129, 1677, 2255],
   [-1119, 1145, 1930, 2207],
   [-1119, 1147, 1964, 2751],
   [-1119, 1180, 2493, 3023],
   [-1119, 1180, 2494, 3039],
   [-1183, 1111, 1389, 1743],
   [-1231, 1114, 1436, 2495]]
private theorem check54 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk54 := by
  unfold chunk54
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 14 5 12 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 14 6 10 8 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 14 6 11 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 14 6 11 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 4 14 6 12 8 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 14 5 6 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 14 5 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 14 5 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 14 5 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 14 5 9 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 14 9 5 6 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 14 12 5 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk55 : List (List Int) :=
  [[-1120, 1147, 1964, 2752],
   [-1120, 1180, 2493, 3024],
   [-1120, 1180, 2495, 3056],
   [-1120, 1181, 2511, 3312],
   [-1120, 1182, 2527, 3568],
   [-1120, 1230, 3295, 3568],
   [-1436, 1385, 1675, 2220],
   [-1436, -2493, 1385, 1677],
   [-1436, -2493, 1419, 2221],
   [-1389, 1401, 1932, 2237],
   [-1437, 1401, 1932, 2237],
   [-1436, -2494, 1453, 2766]]
private theorem check55 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk55 := by
  unfold chunk55
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 15 5 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 15 5 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 15 5 9 11 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 15 5 9 12 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 15 5 9 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 4 15 5 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 11 9 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 5 12 9 11 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 5 12 9 11 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 12 6 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 12 9 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 5 13 9 11 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk56 : List (List Int) :=
  [[-1437, -2510, 1385, 1678],
   [-1469, -3022, 1436, 2494],
   [-1438, 1401, 1932, 2238],
   [-1486, 1401, 1932, 2238],
   [-1436, -2495, 1486, 3295],
   [-1439, 1385, 1677, 2255],
   [-1439, 1388, 1725, 3023],
   [-1439, 1388, 1726, 3039],
   [-1439, 1401, 1930, 2207],
   [-1439, 1401, 1932, 2239],
   [-1439, 1421, 2254, 3295],
   [-1439, 1469, 3022, 3295]]
private theorem check56 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk56 := by
  unfold chunk56
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 5 13 9 12 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 5 13 11 12 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 13 9 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 13 12 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 5 14 9 11 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 9 6 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 9 6 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 9 6 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 9 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 9 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 9 8 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 9 11 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk57 : List (List Int) :=
  [[-1471, 1436, 2493, 3023],
   [-1471, 1436, 2494, 3039],
   [-1487, 1389, 1742, 3295],
   [-1487, 1401, 1932, 2239],
   [-1487, 1436, 2493, 3023],
   [-1487, 1436, 2494, 3039],
   [-1487, -3312, 1436, 2496],
   [-1440, 1387, 1711, 2800],
   [-1440, 1388, 1725, 3024],
   [-1440, 1388, 1727, 3056],
   [-1440, 1389, 1743, 3312],
   [-1440, 1401, 1930, 2208]]
private theorem check57 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk57 := by
  unfold chunk57
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 11 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 11 9 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 12 6 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 12 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 12 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 14 12 9 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 5 15 12 14 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 9 6 10 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 9 6 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 9 6 11 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 9 6 12 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 9 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk58 : List (List Int) :=
  [[-1440, 1403, 1964, 2752],
   [-1440, 1469, 3023, 3312],
   [-1440, 1486, 3295, 3568],
   [-1472, 1436, 2495, 3056],
   [-1488, 1436, 2494, 3040],
   [-1488, 1436, 2495, 3056],
   [-1488, 1438, 2527, 3568],
   [-1520, 1436, 2493, 3024],
   [-1520, 1436, 2494, 3040],
   [-1520, 1437, 2510, 3296],
   [-1692, -2493, 1657, 1933],
   [-1692, -2493, 1659, 1965]]
private theorem check58 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk58 := by
  unfold chunk58
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 9 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 9 11 12 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 9 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 11 9 11 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 12 9 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 12 9 11 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 12 9 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 14 9 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 14 9 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 5 15 14 9 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 12 9 11 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 12 9 11 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk59 : List (List Int) :=
  [[-1692, -2493, 1675, 2221],
   [-1693, 1657, 1932, 2237],
   [-1693, 1659, 1964, 2749],
   [-1692, -2494, 1657, 1934],
   [-1692, -2494, 1659, 1966],
   [-1692, -2494, 1675, 2222],
   [-1692, -2494, 1677, 2254],
   [-1692, -2494, 1709, 2766],
   [-1693, -2510, 1659, 1966],
   [-1693, -2510, 1675, 2222],
   [-1725, -3022, 1659, 1966],
   [-1725, -3022, 1675, 2222]]
private theorem check59 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk59 := by
  unfold chunk59
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 12 9 11 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 12 9 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 12 9 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 13 9 11 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 13 9 11 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 13 9 11 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 13 9 11 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 13 9 11 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 13 9 12 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 13 9 12 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 13 11 12 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 13 11 12 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk60 : List (List Int) :=
  [[-1694, 1657, 1932, 2238],
   [-1742, 1657, 1932, 2238],
   [-1692, -2495, 1662, 2015],
   [-1692, -2495, 1678, 2271],
   [-1692, -2495, 1710, 2783],
   [-1692, -2495, 1742, 3295],
   [-1693, -2511, 1678, 2271],
   [-1694, -2527, 1659, 1967],
   [-1694, -2527, 1675, 2223],
   [-1725, -3023, 1678, 2271],
   [-1725, -3023, 1710, 2783],
   [-1695, 1657, 1932, 2239]]
private theorem check60 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk60 := by
  unfold chunk60
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 13 9 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 13 12 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 14 9 11 7 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 14 9 11 8 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 14 9 11 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 14 9 11 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 14 9 12 8 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 14 9 13 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 14 9 13 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 14 11 12 8 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 14 11 12 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 14 9 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk61 : List (List Int) :=
  [[-1695, 1657, 1933, 2255],
   [-1695, 1659, 1964, 2751],
   [-1695, 1659, 1966, 2783],
   [-1695, 1661, 1998, 3295],
   [-1695, 1675, 2222, 2783],
   [-1695, 1677, 2254, 3295],
   [-1695, 1709, 2766, 3295],
   [-1695, 1725, 3022, 3295],
   [-1743, 1675, 2222, 2783],
   [-1692, -2496, 1710, 2784],
   [-1692, -2496, 1759, 3568],
   [-1695, -2544, 1710, 2784]]
private theorem check61 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk61 := by
  unfold chunk61
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 14 9 7 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 14 9 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 14 9 7 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 14 9 7 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 14 9 8 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 14 9 8 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 14 9 10 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 14 9 11 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 6 14 12 8 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 15 9 11 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 15 9 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 15 9 14 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk62 : List (List Int) :=
  [[-1725, -3024, 1710, 2784],
   [-1726, -3040, 1709, 2768],
   [-1726, -3040, 1711, 2800],
   [-1727, -3056, 1710, 2784],
   [-1742, -3296, 1675, 2224],
   [-1743, -3312, 1710, 2784],
   [-1948, -2495, 1998, 3295],
   [-2204, -2494, 2221, 2766],
   [-2237, -3022, 2220, 2750],
   [-2204, -2495, 2222, 2783],
   [-2204, -2495, 2254, 3295],
   [-2237, -3023, 2222, 2783]]
private theorem check62 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk62 := by
  unfold chunk62
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 15 11 12 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 15 11 13 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 15 11 13 10 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 15 11 14 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 15 12 13 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 6 15 12 14 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 7 14 9 11 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 13 9 11 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 13 11 12 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 14 9 11 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 14 9 11 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 14 11 12 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk63 : List (List Int) :=
  [[-2238, -3039, 2220, 2751],
   [-2207, 2221, 2766, 3295],
   [-2239, 2221, 2766, 3295],
   [-2207, -2544, 2254, 3296],
   [-2237, -3024, 2222, 2784],
   [-2237, -3024, 2271, 3568],
   [-2238, -3040, 2220, 2752],
   [-2238, -3040, 2221, 2768],
   [-2238, -3040, 2223, 2800],
   [-2239, -3056, 2222, 2784],
   [-2239, -3056, 2254, 3296],
   [-2255, -3312, 2222, 2784]]
private theorem check63 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk63 := by
  unfold chunk63
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 14 11 13 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 8 14 9 10 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 8 14 11 10 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 15 9 14 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 15 11 12 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 15 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 15 11 13 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 15 11 13 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 15 11 13 10 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 15 11 14 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 15 11 14 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 8 15 12 14 10 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
private def chunk64 : List (List Int) :=
  [[-2208, 2222, 2783, 3568],
   [-2208, 2254, 3295, 3568],
   [-2495, 2477, 2766, 3295],
   [-2527, 2493, 3022, 3295],
   [-2511, -3312, 2494, 3040],
   [-2496, 2510, 3295, 3568],
   [-2512, 2494, 3039, 3568],
   [-2544, 2493, 3022, 3296],
   [-2749, -3024, 2783, 3568],
   [-2751, -3056, 2766, 3296],
   [-2752, 2766, 3295, 3568],
   [-3056, 3022, 3295, 3568]]
private theorem check64 (h : Coloring) (ctx : Context h) : allSat (assignment h) chunk64 := by
  unfold chunk64
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 8 15 9 10 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 8 15 9 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 9 14 11 10 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 9 14 13 11 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 9 15 12 14 11 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 9 15 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 9 15 12 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 9 15 14 11 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 10 15 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.two 10 15 11 14 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 10 15 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine consSat ?_ ?_
  · exact sat4 (ctx.one 11 15 14 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact nilSat
def cnf : List (List Int) :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++ chunk33 ++ chunk34 ++ chunk35 ++ chunk36 ++ chunk37 ++ chunk38 ++ chunk39 ++ chunk40 ++ chunk41 ++ chunk42 ++ chunk43 ++ chunk44 ++ chunk45 ++ chunk46 ++ chunk47 ++ chunk48 ++ chunk49 ++ chunk50 ++ chunk51 ++ chunk52 ++ chunk53 ++ chunk54 ++ chunk55 ++ chunk56 ++ chunk57 ++ chunk58 ++ chunk59 ++ chunk60 ++ chunk61 ++ chunk62 ++ chunk63 ++ chunk64
private theorem bridge (h : Coloring) (ctx : Context h) : allSat (assignment h) cnf := by
  unfold cnf
  refine appendSat ?_ (check64 h ctx)
  refine appendSat ?_ (check63 h ctx)
  refine appendSat ?_ (check62 h ctx)
  refine appendSat ?_ (check61 h ctx)
  refine appendSat ?_ (check60 h ctx)
  refine appendSat ?_ (check59 h ctx)
  refine appendSat ?_ (check58 h ctx)
  refine appendSat ?_ (check57 h ctx)
  refine appendSat ?_ (check56 h ctx)
  refine appendSat ?_ (check55 h ctx)
  refine appendSat ?_ (check54 h ctx)
  refine appendSat ?_ (check53 h ctx)
  refine appendSat ?_ (check52 h ctx)
  refine appendSat ?_ (check51 h ctx)
  refine appendSat ?_ (check50 h ctx)
  refine appendSat ?_ (check49 h ctx)
  refine appendSat ?_ (check48 h ctx)
  refine appendSat ?_ (check47 h ctx)
  refine appendSat ?_ (check46 h ctx)
  refine appendSat ?_ (check45 h ctx)
  refine appendSat ?_ (check44 h ctx)
  refine appendSat ?_ (check43 h ctx)
  refine appendSat ?_ (check42 h ctx)
  refine appendSat ?_ (check41 h ctx)
  refine appendSat ?_ (check40 h ctx)
  refine appendSat ?_ (check39 h ctx)
  refine appendSat ?_ (check38 h ctx)
  refine appendSat ?_ (check37 h ctx)
  refine appendSat ?_ (check36 h ctx)
  refine appendSat ?_ (check35 h ctx)
  refine appendSat ?_ (check34 h ctx)
  refine appendSat ?_ (check33 h ctx)
  refine appendSat ?_ (check32 h ctx)
  refine appendSat ?_ (check31 h ctx)
  refine appendSat ?_ (check30 h ctx)
  refine appendSat ?_ (check29 h ctx)
  refine appendSat ?_ (check28 h ctx)
  refine appendSat ?_ (check27 h ctx)
  refine appendSat ?_ (check26 h ctx)
  refine appendSat ?_ (check25 h ctx)
  refine appendSat ?_ (check24 h ctx)
  refine appendSat ?_ (check23 h ctx)
  refine appendSat ?_ (check22 h ctx)
  refine appendSat ?_ (check21 h ctx)
  refine appendSat ?_ (check20 h ctx)
  refine appendSat ?_ (check19 h ctx)
  refine appendSat ?_ (check18 h ctx)
  refine appendSat ?_ (check17 h ctx)
  refine appendSat ?_ (check16 h ctx)
  refine appendSat ?_ (check15 h ctx)
  refine appendSat ?_ (check14 h ctx)
  refine appendSat ?_ (check13 h ctx)
  refine appendSat ?_ (check12 h ctx)
  refine appendSat ?_ (check11 h ctx)
  refine appendSat ?_ (check10 h ctx)
  refine appendSat ?_ (check9 h ctx)
  refine appendSat ?_ (check8 h ctx)
  refine appendSat ?_ (check7 h ctx)
  refine appendSat ?_ (check6 h ctx)
  refine appendSat ?_ (check5 h ctx)
  refine appendSat ?_ (check4 h ctx)
  refine appendSat ?_ (check3 h ctx)
  refine appendSat ?_ (check2 h ctx)
  refine appendSat ?_ (check1 h ctx)
  exact check0 h ctx
theorem ofUnsat (cert : ∀ v : ℕ → Bool, (∀ c ∈ cnf, ∃ l ∈ c, v l.natAbs = decide (0 < l)) → False) : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro h hp h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hlast
  by_contra hn
  apply cert (assignment h)
  apply bridge
  constructor
  · exact hp
  · intro a b c d e u0 u1 u2 u3 neg
    exact hn (Or.inl ⟨a, b, c, d, e, u0, u1, u2, u3, neg⟩)
  · intro a b c d e f u0 u1 u2 u3 u4 neg
    exact hn (Or.inr (Or.inl ⟨a, b, c, d, e, f, u0, u1, u2, u3, u4, neg⟩))
  · intro a b x y u v u0 u1 u2 u3 u4 u5 neg
    exact hn (Or.inr (Or.inr (Or.inl ⟨a, b, x, y, u, v, u0, u1, u2, u3, u4, u5, neg⟩)))
  · intro a b x u v w u0 u1 u2 u3 u4 u5 neg
    exact hn (Or.inr (Or.inr (Or.inr (⟨a, b, x, u, v, w, u0, u1, u2, u3, u4, u5, neg⟩))))
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · simpa using h5
  · exact h6
  · simpa using h8
  · simpa using h9
  · simpa using h11
  · exact h12
  · exact hlast.1
  · exact hlast.2
end OMA.E107

namespace OMA.E107

def litHolds (v : Nat → Bool) (l : Int) : Prop := v l.natAbs = decide (0 < l)

def rowHolds (v : Nat → Bool) (c : List Int) : Prop :=
  ∃ l ∈ c, litHolds v l

def rupStep (db : Nat → Option (List Int)) (falses : List Int) : List Nat → Bool
  | [] => false
  | i :: is =>
    match db i with
    | none => false
    | some c =>
      match c.filter (fun l => !(falses.contains l)) with
      | [] => true
      | [x] => x != 0 && rupStep db (-x :: falses) is
      | _ => false

theorem negLitFalse {v : Nat → Bool} {x : Int} (hx : x ≠ 0) (h : litHolds v x) :
    ¬ litHolds v (-x) := by
  unfold litHolds at *
  intro hneg
  rw [Int.natAbs_neg, h] at hneg
  by_cases hpos : 0 < x
  · have hn : ¬0 < -x := by omega
    simp [hpos] at hneg <;> omega
  · have hn : 0 < -x := by omega
    simp [hpos] at hneg <;> omega

theorem rupStep_sound (db : Nat → Option (List Int)) (v : Nat → Bool)
    (hs : ∀ i c, db i = some c → rowHolds v c) (falses : List Int) (ids : List Nat)
    (hf : ∀ l ∈ falses, ¬ litHolds v l)
    (ok : rupStep db falses ids = true) : False := by
  induction ids generalizing falses with
  | nil => simp [rupStep] at ok
  | cons i is ih =>
    cases hc : db i with
    | none => simp [rupStep,hc] at ok
    | some c =>
      obtain ⟨l, hl, h⟩ := hs i c hc
      have hn : l ∉ falses := fun w => hf l w h
      have hrem : l ∈ c.filter (fun z => !(falses.contains z)) := by simpa [hl,hn]
      cases he : c.filter (fun z => !(falses.contains z)) with
      | nil => rw [he] at hrem; contradiction
      | cons x xs =>
        cases xs with
        | nil =>
          have hlx : l = x := by rw [he] at hrem; simpa using hrem
          subst l
          simp only [rupStep,hc,he] at ok
          simp at ok
          apply ih (-x :: falses) _ ok.2
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact negLitFalse ok.1 h
          · exact hf z hz
        | cons y ys => simp only [rupStep,hc,he] at ok; contradiction


def certRows (n : Nat) (xs : List (List Int)) : List (Array (List Int)) :=
  match n with
  | 0 => []
  | m+1 => (xs.take 16).toArray :: certRows m (xs.drop 16)

theorem certRows_sound (v : Nat → Bool) (n : Nat) (xs : List (List Int))
    (h : ∀ c ∈ xs, rowHolds v c) :
    ∀ block ∈ certRows n xs, ∀ c ∈ block, rowHolds v c := by
  induction n generalizing xs with
  | zero => simp [certRows]
  | succ n ih =>
    intro block hb c hc
    rw [certRows, List.mem_cons] at hb
    rcases hb with rfl | hb
    · apply h c
      exact List.mem_of_mem_take (by simpa using hc)
    · exact ih _ (fun z hz => h z (List.mem_of_mem_drop hz)) _ hb _ hc

def findCertRow (table : Array (Array (List Int))) (i : Nat) : Option (List Int) := do
  let block ← table[i / 16]?
  block[i % 16]?

theorem findCertRow_sound (v : Nat → Bool) (table : Array (Array (List Int)))
    (h : ∀ block ∈ table, ∀ c ∈ block, rowHolds v c) (i : Nat) (c : List Int)
    (hi : findCertRow table i = some c) : rowHolds v c := by
  cases hb : table[i / 16]? with
  | none => simp [findCertRow,hb] at hi
  | some b =>
    have hc : b[i % 16]? = some c := by simpa [findCertRow,hb] using hi
    exact h b (Array.mem_of_getElem? hb) c (Array.mem_of_getElem? hc)

def readCert (base : Nat → Option (List Int)) (first : Nat) (fresh : Array (List Int)) (i : Nat) :
    Option (List Int) := if i < first then base i else fresh[i-first]?

def batchCheck (base : Nat → Option (List Int)) (first : Nat) (fresh : Array (List Int)) :
    List (List Int × List Nat) → Bool
  | [] => true
  | (c,ids) :: rest =>
    rupStep (readCert base first fresh) c ids && batchCheck base first (fresh.push c) rest

theorem batchCheck_sound (v : Nat → Bool) (base : Nat → Option (List Int))
    (hs : ∀ i c, base i = some c → rowHolds v c) (first : Nat)
    (fresh : Array (List Int)) (rows : List (List Int × List Nat))
    (hf : ∀ c ∈ fresh, rowHolds v c)
    (ok : batchCheck base first fresh rows = true) :
    ∀ c ∈ (rows.map Prod.fst).toArray, rowHolds v c := by
  induction rows generalizing fresh with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨c,ids⟩ := row
    simp only [batchCheck,Bool.and_eq_true] at ok
    have good : rowHolds v c := by
      apply Classical.byContradiction
      intro hn
      apply rupStep_sound (readCert base first fresh) v _ c ids (fun l hl hh => hn ⟨l,hl,hh⟩) ok.1
      intro i t h
      by_cases hi : i < first
      · exact hs i t (by simpa [readCert,hi] using h)
      · have ht : fresh[i-first]? = some t := by simpa [readCert,hi] using h
        exact hf t (Array.mem_of_getElem? ht)
    intro z hz
    simp at hz
    rcases hz with rfl | hz
    · exact good
    · refine ih (fresh.push c) ?_ ok.2 z ?_
      · intro k hk
        rcases Array.mem_push.mp hk with hk | rfl
        · exact hf k hk
        · exact good
      · simpa using hz

def extendCert (table : Array (Array (List Int))) (rows : List (List Int × List Nat)) :=
  table.push (rows.map Prod.fst).toArray

theorem extendCert_sound (v : Nat → Bool) (table : Array (Array (List Int)))
    (rows : List (List Int × List Nat)) (first : Nat)
    (h : ∀ block ∈ table, ∀ c ∈ block, rowHolds v c)
    (ok : batchCheck (findCertRow table) first #[] rows = true) :
    ∀ block ∈ extendCert table rows, ∀ c ∈ block, rowHolds v c := by
  intro block hb
  rcases Array.mem_push.mp hb with hb | rfl
  · exact h block hb
  · exact batchCheck_sound v _ (findCertRow_sound v table h) first #[] rows (by simp) ok

def rupTrace0 : List (List Int × List Nat) := [
  ([343, -346, 362], [8, 15]),
  ([-600, 616], [10, 2, 22]),
  ([-856, 872], [11, 2, 30]),
  ([858, -874], [11, 8, 31]),
  ([-889, -891, 907], [9, 34]),
  ([889, 892, -908], [7, 35]),
  ([-1111, -1112, 1128], [2, 39]),
  ([-1130, 1132, -1180], [5, 43]),
  ([-1145, 1147, -1163], [9, 44]),
  ([-1145, -1147, 1163], [9, 45]),
  ([1145, 1148, -1164], [7, 46]),
  ([-1402, 1658], [2, 8, 49]),
  ([-1388, 1436], [8, 5, 51]),
  ([1389, -1437, 1693], [8, 52]),
  ([1391, -1439, 1695], [8, 53]),
  ([-1391, -1439, 1695], [8, 54])
]

def rupTrace1 : List (List Int × List Nat) := [
  ([1401, 1402, -1418], [1, 56]),
  ([1486, 1487, -1503], [4, 62]),
  ([1658, -1674], [0, 1, 63]),
  ([1660, -1676], [0, 7, 64]),
  ([1658, 1660, 1948], [5, 65]),
  ([1674, 1676, 2204], [5, 67]),
  ([1964, -2220], [9, 7, 69]),
  ([-1964, 2220], [9, 7, 70]),
  ([-1964, -2220], [9, 7, 71]),
  ([1934, -1966, -2222], [9, 72]),
  ([-2204, 2220, -2476], [3, 76]),
  ([2766, 2767, -2783], [4, 88]),
  ([3022, 3023, -3039], [4, 90]),
  ([3022, -3023, 3039], [4, 91]),
  ([-3022, 3023, -3039], [4, 92]),
  ([3296, -3312, 3568], [4, 98])
]

def rupTrace2 : List (List Int × List Nat) := [
  ([-3296, 3312, -3568], [4, 99]),
  ([-22, -343], [2, 108]),
  ([-38], [10, 2, 113]),
  ([-54], [11, 2, 114]),
  ([-70, -1111], [2, 115]),
  ([-294], [10, 2, 117]),
  ([-296, -633], [9, 119]),
  ([-310], [11, 2, 120]),
  ([-377, -2222], [9, 121]),
  ([-566], [11, 2, 127]),
  ([-568, -889], [9, 131]),
  ([-582, -1111], [2, 136]),
  ([-584, -1145], [9, 145]),
  ([-1658], [10, 2, 150]),
  ([-1402], [829, 795]),
  ([-1674], [829, 802])
]

def rupTrace3 : List (List Int × List Nat) := [
  ([-1659], [10, 2, 151]),
  ([-1660], [10, 2, 152]),
  ([-1676], [833, 803]),
  ([1948], [833, 829, 804]),
  ([2204], [834, 831, 805]),
  ([-1661], [10, 2, 153]),
  ([-1662], [10, 2, 154]),
  ([-1385, -1675], [10, 155]),
  ([-1385, -1677], [10, 156]),
  ([-1385, -1678], [10, 157]),
  ([-1387, -1709], [10, 158]),
  ([-1387, -1710], [10, 159]),
  ([-1388, -1725], [10, 160]),
  ([-1389, -1742], [10, 161]),
  ([-618, -2494], [5, 168]),
  ([-633, -2221], [9, 169])
]

def rupTrace4 : List (List Int × List Nat) := [
  ([-633, -2222], [9, 170]),
  ([-633, -2223], [9, 171]),
  ([-838, -1111], [2, 174]),
  ([-840, -1145], [9, 177]),
  ([-1385, -1675], [11, 183]),
  ([-856, -1401], [9, 184]),
  ([-874, -2493], [5, 200]),
  ([-874, -2494], [5, 201]),
  ([-889, -2221], [9, 203]),
  ([-889, -2222], [9, 204]),
  ([-889, -2224], [9, 205]),
  ([-1130, -2494], [5, 220]),
  ([-1145, -2221], [9, 223]),
  ([-1145, -2222], [9, 224]),
  ([-1145, -2223], [9, 225]),
  ([-2493, -3022], [5, 239])
]

def rupTrace5 : List (List Int × List Nat) := [
  ([-2493, -3023], [5, 240]),
  ([-2493, -3024], [5, 241]),
  ([-2494, -3039], [5, 242]),
  ([-2494, -3040], [5, 243]),
  ([-2495, -3056], [5, 244]),
  ([-2221, -2766], [9, 245]),
  ([-2221, -2767], [9, 246]),
  ([-2221, -2768], [9, 247]),
  ([-2222, -2783], [9, 248]),
  ([-2222, -2784], [9, 249]),
  ([-2223, -2800], [9, 250]),
  ([19, 565, 838], [6, 263]),
  ([19, 858], [6, 825, 264]),
  ([19, 860], [6, 825, 265]),
  ([19, 861], [6, 825, 266]),
  ([19, 863], [6, 825, 267])
]

def rupTrace6 : List (List Int × List Nat) := [
  ([19, 864], [6, 825, 268]),
  ([21, 326, 1111], [8, 270]),
  ([22, 343, 1693], [8, 276]),
  ([22, 343, 1695], [8, 277]),
  ([26, 413, 2510], [4, 286]),
  ([28, 445, 3022], [4, 288]),
  ([29, 462, 3568], [4, 289]),
  ([600, 1401], [818, 1, 292]),
  ([602, 1436, 2493], [818, 293]),
  ([605, 1486], [818, 4, 294]),
  ([858, 1436, 2495], [819, 295]),
  ([70, 1111, 1385], [831, 296]),
  ([70, 1112, 1401], [1, 297]),
  ([74, 1181, 2510], [4, 300]),
  ([93, 1486, 3568], [4, 306]),
  ([156, 2493, 3022], [4, 307])
]

def rupTrace7 : List (List Int × List Nat) := [
  ([157, 2510, 3568], [4, 308]),
  ([189, 3022, 3568], [4, 309]),
  ([565, 838, 1114], [6, 310]),
  ([565, 838, 1116], [6, 311]),
  ([565, 838, 1117], [6, 312]),
  ([565, 838, 1119], [6, 313]),
  ([565, 838, 1120], [6, 314]),
  ([565, 839, 1130], [6, 315]),
  ([565, 842, 1180], [6, 316]),
  ([565, 842, 1183], [6, 317]),
  ([565, 844, 1213], [6, 318]),
  ([856], [6, 825, 830, 319]),
  ([872], [907, 786]),
  ([-1401], [907, 853]),
  ([-1418], [909, 830, 800]),
  ([600], [909, 887])
]

def rupTrace8 : List (List Int × List Nat) := [
  ([616], [911, 785]),
  ([857], [6, 825, 910, 320]),
  ([858, 1436], [6, 825, 321]),
  ([858, 1437], [6, 825, 322]),
  ([858, 1438], [6, 825, 323]),
  ([858, 1439], [6, 825, 324]),
  ([858, 1440], [6, 825, 325]),
  ([859, 1452], [6, 825, 326]),
  ([860, 1469], [6, 825, 327]),
  ([860, 1471], [6, 825, 328]),
  ([860, 1472], [6, 825, 329]),
  ([861, 1487], [6, 825, 330]),
  ([861, 1488], [6, 825, 331]),
  ([862, 1503], [6, 825, 332]),
  ([863, 1520], [6, 825, 333]),
  ([567, 873], [6, 831, 334])
]

def rupTrace9 : List (List Int × List Nat) := [
  ([567, 873], [6, 834, 335]),
  ([567, 874, 1693], [6, 336]),
  ([567, 874, 1694], [6, 337]),
  ([567, 874, 1695], [6, 338]),
  ([567, 876, 1725], [6, 339]),
  ([568, 889], [6, 1, 340]),
  ([568, 891, 1964], [6, 341]),
  ([569, 908, 2237], [6, 342]),
  ([570, 924, 2493], [6, 343]),
  ([570, 924, 2495], [6, 344]),
  ([570, 924, 2496], [6, 345]),
  ([570, 927, 2544], [6, 346]),
  ([293, 583, 1129], [831, 347]),
  ([602, 1436, 2495], [821, 349]),
  ([317, 974, 3568], [4, 356]),
  ([326, 1111, 1385], [831, 357])
]

def rupTrace10 : List (List Int × List Nat) := [
  ([326, 1111, 1693], [8, 358]),
  ([326, 1111, 1695], [8, 359]),
  ([330, 1181, 2510], [4, 366]),
  ([332, 1213, 3022], [4, 368]),
  ([333, 1230, 3568], [4, 369]),
  ([343, 1385, 2237], [834, 371]),
  ([343, 1385, 2239], [834, 372]),
  ([343, 1693, 2511], [8, 374]),
  ([343, 1693, 2512], [8, 375]),
  ([343, 1694, 2527], [8, 376]),
  ([343, 1695, 2544], [8, 377]),
  ([343, 1389, 1742], [4, 380]),
  ([344, 2237], [909, 7, 382]),
  ([348, 1469, 3022], [4, 389]),
  ([349, 1486, 3568], [4, 390]),
  ([412, 2493, 3022], [4, 391])
]

def rupTrace11 : List (List Int × List Nat) := [
  ([413, 2510, 3568], [4, 393]),
  ([445, 3022, 3568], [4, 394]),
  ([838, 1112], [909, 1, 395]),
  ([1111, 1385, 2237], [834, 398]),
  ([1111, 1385, 2239], [834, 399]),
  ([1112, 2237], [909, 7, 404]),
  ([1117, 1486, 3568], [4, 411]),
  ([1163, 2221, 2766], [4, 412]),
  ([1180, 2493, 3022], [4, 413]),
  ([1213, 3022, 3568], [4, 414]),
  ([1693, 2510], [8, 4, 416]),
  ([1388, 1725, 3022], [4, 417]),
  ([2237, 3022], [909, 7, 418]),
  ([2237, 3023], [909, 7, 419]),
  ([2238, 3039], [909, 7, 420]),
  ([2239, 3056], [909, 7, 421])
]

def rupTrace12 : List (List Int × List Nat) := [
  ([1933, 2254], [909, 4, 422]),
  ([1436, 2493, 3022], [4, 423]),
  ([1437, 2510, 3568], [4, 426]),
  ([1453, 2766, 3568], [4, 427]),
  ([1469, 3022, 3568], [4, 428]),
  ([1981, 3022], [833, 4, 429]),
  ([1675, 2221, 2766], [4, 430]),
  ([2221, 2766, 3568], [4, 431]),
  ([2493, 3022, 3568], [4, 432]),
  ([-21, -326, 36], [825, 433]),
  ([-70, 19], [6, 825, 435]),
  ([-26, 22, 343], [8, 440]),
  ([-26, 36, 858], [825, 441]),
  ([-26, 70, 1111], [8, 442]),
  ([-74, 22, 343], [8, 443]),
  ([-90, 19, 570], [6, 444])
]

def rupTrace13 : List (List Int × List Nat) := [
  ([-156, 601, 1420], [818, 451]),
  ([-29, 36, 861], [825, 452]),
  ([-93, 19, 573], [6, 454]),
  ([-326, -1112, 568], [6, 460]),
  ([-343, 568], [2, 6, 461]),
  ([-343, 293, 584], [2, 462]),
  ([-343, -1385, 569], [6, 463]),
  ([-298, 858], [6, 825, 465]),
  ([-314, 858], [6, 825, 466]),
  ([-330, 858], [6, 825, 467]),
  ([-330, 567, 874], [6, 468]),
  ([-330, 569, 906], [6, 469]),
  ([-330, 295, 617], [831, 470]),
  ([-330, 344], [909, 1, 471]),
  ([-346, 565, 842], [6, 472]),
  ([-346, 567, 874], [6, 473])
]

def rupTrace14 : List (List Int × List Nat) := [
  ([-346, 569, 906], [6, 474]),
  ([-346, 295, 617], [831, 477]),
  ([-346, 360], [0, 1, 479]),
  ([-312, -891, 571], [6, 480]),
  ([-295, -620, 377], [7, 481]),
  ([-362, 343, 1388], [5, 483]),
  ([-332, 295, 617], [834, 484]),
  ([-348, 295, 617], [834, 485]),
  ([-412, 860], [6, 825, 486]),
  ([-412, 567, 876], [6, 487]),
  ([-412, 568, 892], [6, 488]),
  ([-412, 569, 908], [6, 489]),
  ([-412, 295, 617], [834, 494]),
  ([-412, 296, 633], [7, 495]),
  ([-412, 312, 889], [7, 496]),
  ([-412, 328, 1145], [7, 498])
]

def rupTrace15 : List (List Int × List Nat) := [
  ([-412, 343, 1385], [834, 499]),
  ([-412, 344], [909, 7, 500]),
  ([-317, 861], [6, 825, 501]),
  ([-333, 861], [6, 825, 502]),
  ([-413, 861], [6, 825, 509]),
  ([-413, 344, 1933], [909, 516]),
  ([-445, 861], [6, 825, 517]),
  ([565, 840], [10, 2, 522]),
  ([-1385, 584, 1145], [10, 523]),
  ([-565, -842, 633], [1, 524]),
  ([-602, 584, 1145], [1, 525]),
  ([-567, -876, 633], [7, 527]),
  ([-570, -924, 633], [7, 530]),
  ([-583, -1132, 633], [7, 532]),
  ([-1388, 569, 908], [10, 533]),
  ([-1388, 633], [10, 7, 534])
]

def rupTrace16 : List (List Int × List Nat) := [
  ([-618, 585, 1164], [5, 535]),
  ([-618, 633], [5, 7, 536]),
  ([-1385, 840, 1145], [11, 544]),
  ([-838, -1114, 889], [1, 545]),
  ([-858, 838, 1111], [8, 546]),
  ([-858, 839, 1129], [831, 547]),
  ([-858, 840, 1145], [1, 548]),
  ([-1419, 840, 1147], [913, 549]),
  ([-840, -1148, 889], [7, 550]),
  ([-842, -1180, 889], [7, 551]),
  ([-1388, 841, 1164], [11, 552]),
  ([-1388, 889], [11, 7, 553]),
  ([-858, -1436, 889], [7, 555]),
  ([-874, 841, 1164], [5, 557]),
  ([-874, 889], [5, 7, 558]),
  ([-906, 889], [836, 7, 559])
]

def rupTrace17 : List (List Int × List Nat) := [
  ([-924, 839, 1129], [834, 564]),
  ([-924, 840, 1145], [7, 566]),
  ([-1389, 874, 1693], [11, 568]),
  ([-1389, 907, 2221], [11, 569]),
  ([-861, 889, 2205], [1, 581]),
  ([-861, 889, 2237], [7, 582]),
  ([-862, 889, 2238], [7, 596]),
  ([-863, 889, 2239], [7, 603]),
  ([-864, 974, 3568], [4, 612]),
  ([-1114, 1128], [0, 1, 613]),
  ([-1145, 1128], [9, 832, 614]),
  ([-1114, -1436, 1145], [7, 615]),
  ([-1130, 1145], [5, 7, 617]),
  ([-1130, 1163, 2220], [5, 618]),
  ([-1162, 1145], [836, 7, 619]),
  ([-1180, 1111, 1385], [834, 621])
]

def rupTrace18 : List (List Int × List Nat) := [
  ([-1180, 1112], [909, 7, 623]),
  ([-1180, 1128], [0, 7, 624]),
  ([-1117, 1145, 2237], [7, 631]),
  ([-1181, 1112, 1933], [909, 634]),
  ([-1181, -2510, 1128], [838, 642]),
  ([-1119, 1145, 2207], [1, 654]),
  ([-1120, 1230, 3568], [4, 665]),
  ([-1389, 2237], [909, 7, 669]),
  ([-1437, 2237], [909, 7, 670]),
  ([-1438, 2238], [909, 7, 674]),
  ([-1486, 2238], [909, 7, 675]),
  ([-1436, -2495, 1486], [4, 676]),
  ([-1439, 2207], [909, 1, 680]),
  ([-1439, 2239], [909, 7, 681]),
  ([-1439, 1421, 2254], [4, 682]),
  ([-1439, 1469, 3022], [4, 683])
]

def rupTrace19 : List (List Int × List Nat) := [
  ([-1487, 1389, 1742], [4, 686]),
  ([-1487, 2239], [909, 7, 687]),
  ([-1440, 2208], [909, 1, 695]),
  ([-1440, 1486, 3568], [4, 698]),
  ([-2493, 1933], [5, 0, 706]),
  ([-2493, 1965], [5, 832, 707]),
  ([-2493, 1675, 2221], [5, 708]),
  ([-1693, 2237], [0, 7, 709]),
  ([-1693, 1964, 2749], [832, 710]),
  ([-2494, 1934], [5, 0, 711]),
  ([-2494, 1966], [5, 832, 712]),
  ([-2494, 1675, 2222], [5, 713]),
  ([-2494, 1677, 2254], [5, 714]),
  ([-2494, 1709, 2766], [5, 715]),
  ([-1693, -2510, 1966], [832, 716]),
  ([-1725, -3022, 1966], [832, 718])
]

def rupTrace20 : List (List Int × List Nat) := [
  ([-1694, 2238], [0, 7, 720]),
  ([-1742, 2238], [0, 7, 721]),
  ([-2495, 2015], [5, 838, 722]),
  ([-2495, 1678, 2271], [5, 723]),
  ([-2495, 1710, 2783], [5, 724]),
  ([-2495, 1742], [5, 4, 725]),
  ([-1694, -2527, 1967], [832, 727]),
  ([-1695, 2239], [0, 7, 731]),
  ([-1695, 1933, 2255], [0, 732]),
  ([-1695, 1964, 2751], [832, 733]),
  ([-1695, 1966, 2783], [832, 734]),
  ([-1695, 1998], [837, 4, 735]),
  ([-1695, 1677, 2254], [4, 737]),
  ([-1695, 1709, 2766], [4, 738]),
  ([-1695, 1725, 3022], [4, 739]),
  ([-2496, 1710, 2784], [5, 741])
]

def rupTrace21 : List (List Int × List Nat) := [
  ([-2496, 1759, 3568], [5, 742]),
  ([-2495, 1998], [835, 4, 750]),
  ([-2494, 2221, 2766], [836, 751]),
  ([-2495, 2222, 2783], [836, 753]),
  ([-2495, 2254], [836, 4, 754]),
  ([-2207, 2221, 2766], [4, 757]),
  ([-2239, 2221, 2766], [4, 758]),
  ([-2208, 2254, 3568], [4, 769]),
  ([-2495, 2477, 2766], [4, 770]),
  ([-2527, 2493, 3022], [4, 771]),
  ([-2496, 2510, 3568], [4, 773]),
  ([-2752, 2766, 3568], [4, 778]),
  ([-3056, 3022, 3568], [4, 779]),
  ([2238, -3296, -3312], [908, 912, 1082, 1104, 1105, 889, 163, 801, 925, 1062, 826, 20, 996, 930, 953, 955, 854, 1079, 1129, 259]),
  ([1742, 2237], [1079, 955, 1088, 996, 923, 826, 1061]),
  ([-889, 2237, -3296], [1134, 826, 858, 996, 748, 949, 852])
]

def rupTrace22 : List (List Int × List Nat) := [
  ([2237, 2494, 3039, -3296], [1080, 1095, 915, 970, 256, 1135, 1052, 1060, 689, 923]),
  ([1693, -1437, 874], [1058, 797]),
  ([-1675, -2221, 1114, -1180, -924], [1073, 839, 216, 1071, 1056, 850, 122, 898]),
  ([-2220], [806, 808]),
  ([-1964], [1139, 807]),
  ([-2476], [1139, 836, 810]),
  ([-1708], [1140, 832, 833, 66]),
  ([1695, -1439], [798, 799]),
  ([1933, -1469, 889, 3022], [1092, 574, 959, 1016]),
  ([2493, -1675, 858, 295, 413, -2237, 908, -3296], [836, 259, 917, 1087, 77, 959, 256, 1016, 1019, 1020, 884, 164, 988, 576, 112]),
  ([861, 889, 908, 2494, 3039, -3296], [912, 1139, 1136, 259, 878, 923, 1028, 103, 689, 1052, 917, 1000, 1001, 1084, 1087, 355, 364, 1143, 1144, 251, 1116, 840, 666, 1145, 1093, 214, 254, 1138, 1125]),
  ([858, 2766, 2254, -2493, 2494, 3039], [1139, 914, 917, 1000, 1001, 214, 1084, 1143, 355, 364, 1125, 1116, 1138, 840, 666]),
  ([839, 1695, -584, 1130, 2768, 1436, -1725, -3040, 3039], [1142, 867, 685, 921, 386, 599, 560, 879, 100, 475, 139, 142, 745, 396]),
  ([565, 1436, 889, 2494, 3039], [908, 1054, 386, 1007, 111, 407, 1043, 290, 1006, 657, 1049]),
  ([-2221, -1129, 839, -567, -602, 1436, 2254, -1725, -3040, 3039], [1139, 867, 685, 921, 860, 871, 216, 1068, 1034, 563, 1148, 129, 1116]),
  ([-2493, 889, -3040, 2495, 3039, -2238, -3296], [867, 1136, 259, 1051, 971, 1054, 1092, 1093, 251, 254, 1147, 1052, 941, 386, 407, 1007, 1065, 1149, 122, 1045, 1150, 763, 1126, 1094, 967, 229, 1063, 137, 792, 879, 1068, 1034, 100, 475])
]

def rupTrace23 : List (List Int × List Nat) := [
  ([889, -3040, 2495, 3039, -2238, -3296], [913, 1139, 867, 1136, 259, 189, 1151, 977, 968, 959, 895, 1052, 1016, 992, 876, 917, 1000, 1085, 1087, 1143, 355, 1144, 1115, 251, 233, 1086, 1116, 571, 539, 840, 851, 100, 666, 1071, 1067, 1138, 827, 850, 1126, 490, 898, 254, 123, 627]),
  ([858, -907, 2221, 568, 3022, 908, -3296], [912, 908, 996, 20, 787, 917, 931, 1084, 1118, 1125, 844, 254, 1093, 959, 895, 1019, 1025, 450, 112, 437]),
  ([2493, -907, 568, 3022, 908], [996, 959, 895, 1019, 1025, 112, 437, 883, 450, 1118, 844]),
  ([-3040, 2495, 3039, -2238, -3296], [908, 912, 1140, 867, 212, 1136, 259, 1152, 826, 856, 20, 934, 788, 1154, 854, 1093, 931, 254, 1111, 1126]),
  ([-2493, -889, -3296], [912, 908, 826, 20, 856, 854, 1093, 931, 254, 1111, 1126]),
  ([-889, -2238, -3296], [1140, 826, 856, 858, 1135, 996, 934, 259, 788, 981, 1156, 968, 959, 1154, 1072, 1018, 1025, 1024, 595, 995, 839, 36, 38, 982, 748, 209, 213, 237, 254, 955, 1115, 976, 577, 945, 883, 820, 625, 13, 437, 107, 110, 1023, 1031, 851]),
  ([-3022, 3040, -3296], [94, 95]),
  ([-3024, 3022, 889], [865, 977, 959, 1052, 1016, 917, 194, 1087]),
  ([2493, 3022, 889, 1420, -3296], [912, 1139, 977, 968, 959, 895, 1052, 1016, 992, 876, 917, 103, 1084, 1087, 1143, 1020, 1144, 1115, 251, 233, 1116, 1086, 571, 840, 539, 851, 666, 1071, 100, 1067, 164, 827, 850, 490, 898, 1125, 123, 254, 627]),
  ([858, -412, 2766, 2254, -2493, 3039], [912, 1139, 876, 914, 1147, 103, 1100, 1122, 1020, 840, 164, 666]),
  ([1385, -873, 1675, 1130, 1436, 2254, 3040, 2495, 889, 3039], [1139, 909, 1054, 370, 397, 817, 820, 280, 892, 1007, 790, 129, 1100, 1116, 704, 1149, 926, 122, 599]),
  ([1677, 1130, 1436, 2254, 3040, 889, 3039], [1100, 1116, 704, 407, 1149, 926, 1065, 122, 599]),
  ([-2221, -858, -412, 2254, 3040, 2495, 889, 3039], [1139, 912, 909, 1052, 1016, 1054, 860, 1068, 1163, 840, 1024, 817, 280, 1007, 129, 563, 164, 216, 1009, 1045, 103, 986, 892, 891, 790, 850, 122, 875]),
  ([-412, 2766, 2254, -2493, 3040, 2495, 889, 3039], [1161, 1052, 1164, 1126, 1122, 1063, 704, 926]),
  ([2221, 1436, 2766, 3040, 889], [1126, 1122, 1063, 704, 926]),
  ([2494, -1677, -2221, 1436, 3040, 889, 3039], [1139, 1054, 386, 685, 704, 407, 1149, 1007, 921, 926, 1065, 129, 605, 122, 563, 1056, 216])
]

def rupTrace24 : List (List Int × List Nat) := [
  ([1675, 1130, 1436, 2254, 3040, -3056, 889, 3039], [1139, 1163, 840, 868, 397, 1162, 820, 563, 299, 921, 61, 215, 647, 41]),
  ([1114, 842, -858], [25, 23]),
  ([-565, -839, 633, -858], [1033, 122, 1065, 1169]),
  ([1114, 36, 617, 1385, -858, 2495, 889], [912, 1052, 1169, 299, 1049, 820, 986, 943, 103, 985, 1004, 273]),
  ([-858, 2766, 2254, 3040, -3056, 889, 3039], [908, 912, 868, 1052, 1166, 847, 860, 1068, 1163, 840, 1168, 164, 196, 216, 927, 1045, 1170, 111, 1171, 1043, 875, 434, 103, 280, 1009]),
  ([-3056, 3039, -2238, -3296], [913, 825, 1139, 908, 909, 1157, 189, 868, 1155, 1158, 1160, 1092, 1093, 251, 254, 1172, 914, 1001, 1147, 162, 214, 1100, 1122, 18, 840, 937, 666, 1138, 196, 216, 273, 927, 1056, 111, 985, 943, 820, 850, 892, 898, 790, 122]),
  ([858, 3056, 889, 1420, -3296], [825, 1139, 975, 914, 915, 917, 1001, 1080, 1143, 259, 1160, 1092, 1093, 162, 214, 251, 254, 18, 1124, 1116, 1126, 937, 365, 840, 1138, 666]),
  ([1114, 3056, 889, 3039, 1420, -3296], [1174, 1052, 408, 407, 1124, 867, 251, 1158, 1092, 1160]),
  ([-3022, 3039, -3296], [259, 1158, 1136, 867]),
  ([-3296, -3312, -3568], [913, 1139, 912, 1133, 189, 261, 1157, 1054, 1173, 975, 1174, 1052, 1175, 1043, 1065, 1176, 1160, 1092, 1093, 251, 254, 1124, 1126, 387, 699, 1155, 860, 1007, 922, 1068, 1163, 129, 563, 164, 216, 1009, 1045, 103, 122, 875]),
  ([-2221, 2254, -860, -567, -346, 838, 889, -1128, 3040, 1436, 3039], [1139, 912, 914, 860, 1068, 1163, 129, 563, 164, 216, 1009, 1045, 103, 122, 875]),
  ([565, -346, 3056, 2495, 838, 889], [902, 1006, 662, 1049]),
  ([2221, -1131, -1129, -860, -90, -346, 3056, -602, 2495, 889, -2493], [1140, 975, 1093, 1126, 1094, 228, 561, 851, 1048, 1068, 1034, 794, 137, 42, 475, 100, 116, 880, 991, 610, 529]),
  ([19, 633, -90, 3056, 2495], [880, 991, 610, 1036]),
  ([3056, 2495, 838, 889, -1128, 3040, -2493, 1436], [1142, 941, 914, 387, 699, 304, 922, 1179, 122, 1045, 560, 1180, 847, 860, 869, 1068, 1034, 1181, 100, 475, 139, 1101, 1117, 704, 599, 926]),
  ([-2221, -3056, 2495, 838, -1128, -2493, 1436, 3296], [1140, 1142, 823, 819, 941, 863, 865, 93, 1093, 914, 860, 869, 1068, 1034, 1046, 777, 178, 1113, 655, 1143, 901, 61, 122, 921, 560, 599, 354, 879, 926, 106, 100, 704, 12, 1101, 280, 139, 475])
]

def rupTrace25 : List (List Int × List Nat) := [
  ([1130, -346, 583, 839, -19, 1147, -3056, 2495, -568, -1933, 1436, 3296], [1140, 941, 903, 475, 100, 17, 1034, 561, 226, 921, 766, 61, 1085]),
  ([-1130, 1147], [1139, 1068, 1069, 792]),
  ([839, -19, 1147, -1675, -3056, 2495, -568, 2255, -1933, 1436, 3296], [1185, 839, 914, 1045, 137, 1184, 280, 817, 950, 373, 766, 218]),
  ([-22, -1677, 565, 1385, -3056, 838, 3296], [908, 817, 434, 950, 111, 766, 927, 198]),
  ([-19, 1147, -1675, -3056, 2495, 838, 889, -1128, 2255, -1933, 1436, 3039, 3296], [912, 908, 839, 933, 103, 1186, 122, 26, 175, 1149, 901, 851, 846, 653, 1077, 1187, 280, 1009, 166, 766, 759, 1111, 351]),
  ([2495, 838, 889, -1128, 2255, -2493, 1436, 3039, 3296], [863, 865, 93, 1093, 1092, 854, 914, 1182, 1183, 1094, 1166, 839, 228, 1188, 879, 875, 1063, 122, 766, 1045, 218, 600, 373, 128, 817, 1007, 280]),
  ([-3568, -1966, -2493, 346, -1129, -2495, -858], [1139, 1141, 1121, 1124, 1092, 74, 253, 255, 1107, 1123, 841, 217, 1094, 370, 869, 817, 1128, 278, 190]),
  ([2766, 3568, 346, -2495, -858], [1141, 1131, 1128, 383, 190]),
  ([-2493, 346, -1129, -2495, 1436], [1124, 218, 914, 863, 864, 812, 386, 1098, 1190, 897, 961, 1191, 869, 1094, 839, 518, 817, 281, 459, 1130, 192]),
  ([36, -90, 874, -29, 1678, -1675, -1486], [993, 447, 589, 128]),
  ([-1675, 839, -1966, -1129, -1486, 3568, 343, -3024, 2493, -2495, 1436], [1140, 977, 914, 839, 217, 949, 1123, 761, 208, 230, 219, 934, 1185, 520, 826, 903, 886, 1054, 453, 1193, 109, 1046, 561, 227, 920, 1097, 673]),
  ([840, 1675, -1966, -3022, -2495, 1436], [1140, 914, 1046, 861, 1123, 1099, 230, 673, 561, 920]),
  ([839, -1966, -1129, -1486, 3568, 343, -20, -3024, 2493, -2495, 1436], [1140, 977, 796, 1194, 1195, 851, 106, 1068, 353, 1096, 776, 872, 719, 717, 515, 960]),
  ([-2783, -22, 343, -839, -1966, 1675, 3568, -3022, 1436], [1140, 908, 796, 872, 208, 1099, 719, 934, 505, 515, 826, 948, 960, 1054, 646, 717, 1065, 1043, 929, 122, 111, 434]),
  ([343, -839, 1147, -1966, 1675, 3568, 2493, -2495, 1436], [1140, 1142, 977, 914, 796, 1013, 784, 279, 385, 1197, 776, 1108, 1123, 632, 843, 848, 401, 1170, 850, 900]),
  ([838, 1180, 565, 2783, 1147, 3568, 2493], [1140, 900, 902, 632, 661, 776])
]

def rupTrace26 : List (List Int × List Nat) := [
  ([2783, 889, -346, -839, 1147, 3568, 2493, -2495, 1436], [1142, 914, 1108, 1123, 843, 848, 1170, 1006, 1049, 1199, 850, 1043, 401, 406, 776]),
  ([-1230, -617, 1436, -3024, 1114, 1111, 2222, 3568], [646, 1099, 839, 963, 644, 761, 167]),
  ([-346, 618, 1436, -3024, -838, 889, 2222, 3568, 2493], [912, 1043, 298, 986, 103, 630, 966, 850, 1054, 984, 1007, 1009, 1201, 948, 1027, 503, 1061, 761, 167, 589, 128, 1099, 717, 673, 978, 59]),
  ([2494, -2271, -1675, 346, 1180, 1436, 1114, 874, 3568, 2493], [912, 908, 298, 986, 103, 630, 966, 521, 646, 886, 948, 453, 504, 1002, 1004, 111, 167, 1193]),
  ([-333, -2271, -1675, 295, -1486, 1180, 874, 2493], [1027, 504, 1002, 1004, 128, 167, 589]),
  ([-1675, 1180, 1436, 1114, 874, -3024, 1111, 2222, 3568], [912, 908, 865, 298, 986, 103, 630, 966, 361, 839, 963, 761, 1204, 948, 1201, 644, 1004, 199, 272, 927, 985, 111]),
  ([889, -858, -3024, -838, 2222, 3568], [865, 984, 850, 1054, 1055, 1043, 1052, 1169, 630, 1049, 966, 1205, 1099, 425, 673, 646, 920, 948, 195, 1027, 504, 60, 590, 592, 1003, 410, 135, 728]),
  ([839, -842, 874], [27, 28]),
  ([-839, 36, 326, -1128, 1933, -413, 1120, 568], [908, 122, 26, 902, 851, 850, 514, 881, 436]),
  ([1111, -1180, -333, 1933, 2493, -907, -1693, 2222, 568, 3568], [1140, 1072, 995, 1095, 984, 235, 210, 996, 881, 1071, 839, 719, 717, 505, 896, 960, 1038, 1050, 112, 439, 436, 989, 514, 457, 851, 1016, 1031, 561, 124, 793]),
  ([2510, 328, 36, -565, -333, 1933, 1164, 2493, 2222, 568, 3568], [1140, 984, 996, 896, 960, 1029, 514, 437, 851, 987, 457, 1016, 1024, 561, 839, 793, 719, 124, 505, 1050]),
  ([-2510, 3312, 2493, -1693, -891, 343, 2222], [1095, 717, 1102, 839, 208, 1024, 755, 392]),
  ([-1114, 1163, -1436], [1140, 1067, 616, 793]),
  ([-1111, 1114, -565, -1385, -889, 874, 3568], [912, 908, 1140, 826, 20, 929, 1095, 856, 983, 934, 207, 1093, 984, 235, 857, 996, 930, 1104, 1157, 815, 1211, 960, 839, 719, 515, 1050, 124, 81, 206, 1002, 946, 1075, 827, 790, 122, 1207, 1169, 876, 918, 999, 1091, 513, 639, 510, 100, 1032, 537, 793]),
  ([-565, 36, -889, 874, 3568], [912, 908, 1140, 826, 20, 929, 1095, 856, 983, 934, 207, 1093, 984, 235, 857, 996, 930, 1104, 1157, 815, 1211, 960, 896, 81, 206, 1029, 437, 987, 457, 1024, 839, 719, 515, 1050, 1016, 1007, 279, 1002, 946, 1075, 995, 124, 1212, 1213, 881, 436, 514, 851, 793, 561]),
  ([36, -889, 874, 3568], [1140, 912, 908, 826, 20, 930, 1104, 929, 1095, 856, 983, 934, 207, 1093, 984, 81, 206, 1002, 857, 996, 1157, 815, 1211, 946, 1075, 995, 960, 1029, 1007, 437, 279, 1214, 1031, 851, 1067, 514, 898, 436, 850, 881])
]

def rupTrace27 : List (List Int × List Nat) := [
  ([-889, 874, 3568], [908, 912, 1140, 826, 856, 857, 20, 996, 934, 983, 929, 930, 788, 207, 1095, 1104, 1093, 1157, 984, 815, 210, 1211, 960, 1215, 112, 1019, 1038, 392, 515, 755, 1103, 208]),
  ([1111, 2494, 1385, 2493, -2239, -2238, 330, -873, 3568], [1071, 504, 364, 948, 82, 644, 199]),
  ([565, 838, -1437, 1130, -1675, 1677, 2493], [1031, 903, 851, 175, 898, 899, 1067, 626, 59]),
  ([858, -570], [825, 18, 19]),
  ([2510, 1147, -1675, 1677, 2493, -2239, -2238, 330, -36, 889, 3568], [908, 1140, 1185, 839, 984, 111, 927, 978, 83, 1217, 850, 1218, 109, 561, 567, 920, 936, 673, 1052, 1219]),
  ([-873, -1678, -1675, -1111, -1966, 2493, 3568, 858], [909, 1140, 820, 892, 790, 850, 1219, 936, 984, 787, 1216, 1051, 933, 918, 1090, 1127, 915, 1080, 876, 198, 197, 199, 768, 761, 230, 692, 1185, 567, 222, 1218, 17, 109, 122, 100, 988, 1056, 284, 137, 491]),
  ([1147, 26, -1678, -1675, -1111, 2493, 3568, 858], [909, 1140, 820, 892, 790, 850, 1219, 936, 984, 787, 1216, 1051, 933, 915, 1080, 918, 914, 876, 616, 567, 898, 17, 122, 100, 1056, 137, 219, 761, 692, 284, 222, 491]),
  ([-1147, -1966, -924, 3568, -2208], [179, 230, 1057, 768, 861]),
  ([-1675, -1111, -2510, 2493, 3568, 858], [1140, 1219, 936, 918, 1090, 787, 915, 1137, 1102, 1223, 567, 850, 914, 616, 898, 109, 988, 839, 1222, 672]),
  ([-1111, -2510, 2493, 3568, 858], [1140, 909, 1142, 1219, 936, 918, 1090, 787, 915, 1137, 1102, 1223, 567, 914, 616, 1080, 984, 259, 815, 1216, 1051, 933, 1096, 876, 820, 850, 892, 790, 898, 17, 109, 122, 100, 988, 565, 1224, 717, 872, 776, 692, 284, 222, 1016, 491, 193, 140, 697, 730]),
  ([3023, 3312, -3022, 2493, -1440], [392, 697, 1016, 193]),
  ([2783, 2493, 3568, 858], [1140, 1142, 918, 984, 915, 1080, 259, 815, 1226, 1219, 936, 787, 1216, 1051, 933, 1137, 1096, 1090, 917, 1143, 1001, 914, 876, 1114, 776, 1223, 692, 363, 616, 567, 222, 730, 1073, 843, 622, 850, 898, 109, 122, 17, 988, 565, 100, 284, 140, 491]),
  ([-1111, -1710, -412, -840, 1114, 1132, -924, -568, -19], [909, 1142, 820, 850, 892, 898, 790, 122, 17, 565, 100, 140, 491]),
  ([-1710, -412, -1725, 2493, 3568, 858], [1140, 912, 1142, 876, 103, 1020, 1219, 936, 918, 1090, 984, 1103, 1223, 567, 914, 616, 1227, 872, 719, 839, 222, 787, 1216, 933, 915, 1080, 1001, 843, 1228, 622, 504, 363, 948, 761, 644, 167]),
  ([3568, 1111, -617, -1725, 2493, 858], [915, 1080, 1001, 984, 1227, 872, 719, 839, 1071, 504, 363, 948, 761, 644, 167]),
  ([-3024, 889, -3568, 1111, 1710, -1725, 2493, 858], [915, 1080, 1001, 744, 1159, 873, 1103, 719, 255, 839, 755, 1071, 362])
]

def rupTrace28 : List (List Int × List Nat) := [
  ([-3022, -583, 1675, 842, -1128, -3568, 1111, 1710, -860, -1725, 858], [917, 844, 916, 1081, 261, 679, 1143, 1219, 918, 1103, 193, 68, 719, 255, 845, 143, 873, 730, 743, 697, 939, 749, 658, 606, 905, 122]),
  ([3022, -2766, -2254, 1675, -568, -3568, -412, 858], [869, 826, 1022, 1016, 917, 1143, 1115, 876, 981, 1087, 133, 1144, 576, 789, 172, 1019, 1021, 134, 104, 736, 255, 75, 575, 1011, 21]),
  ([-568, 1145, 1111, 1710, -412, -1725, 2493, 858], [912, 1142, 876, 103, 1020, 1230, 1016, 917, 1143, 1001, 826, 1231, 363, 1073, 1049, 1071, 622, 839, 840, 1032, 842, 1116, 100, 1117, 1233, 222, 1232, 491]),
  ([568, -326, -412, -1725, 2493], [933, 996, 995, 857, 1024, 1072, 839, 968, 719]),
  ([1111, 1710, -412, -1725, 2493, 858], [912, 876, 103, 1020, 844, 917, 1143, 1085, 1001, 497, 1230, 1235, 826, 1234, 1231, 860, 861, 363, 1126, 1071, 839, 840, 719, 1116, 1233]),
  ([889, 3022, -1385, -1111, 1388, 2493, 858], [913, 1140, 909, 1142, 1139, 959, 1016, 917, 1087, 984, 1143, 840, 1116, 839, 820, 892, 790, 850, 1219, 936, 1113, 1115, 915, 1080, 188, 1085, 918, 914, 876, 933, 1160, 1144, 1233, 74, 226, 777, 1126, 1117, 253, 1057, 1067, 1032, 693, 870, 871, 842, 1048, 898, 100, 811, 794, 122, 492, 736, 565, 147, 146, 139, 562, 491, 125, 650, 649, 252, 691, 89]),
  ([565, 838, -1436], [1031, 898, 851, 1067]),
  ([1145, -1385, -1111, -1725, 2493, 858], [1140, 909, 1139, 841, 839, 820, 892, 790, 914, 850, 1238, 122, 844, 1219, 936, 917, 1143, 1113, 915, 1080, 918, 876, 1057, 1067, 1032, 109, 16, 100, 988, 826, 1237, 752, 222, 1103, 719, 872, 873, 809, 86, 1227, 253, 679, 729, 68, 1226, 283, 1228, 491, 743, 749, 143, 939, 606]),
  ([-1385, -1111, -1725, 2493, 858], [908, 912, 914, 850, 1238, 844, 917, 1143, 1085, 916, 1081, 839, 840, 1116, 1239, 860, 861, 1126, 719, 736, 984, 959, 895, 1233, 238, 261, 1025, 20, 996, 679, 1017, 450, 594, 437, 110]),
  ([3022, 1385, 1388, 1965, 2493, 843, 567, 858], [917, 1143, 916, 1081, 984, 959, 1087, 261, 1016, 1024, 1017, 575, 679, 996, 594, 132, 238, 1114]),
  ([-1725, 1965, -1147, 2493, -36, 2222, -1111, 858], [908, 111, 927, 914, 850, 1238, 110, 916, 1081, 915, 1080, 918, 917, 844, 1240, 1241, 81, 1103, 198, 231, 230, 677, 767, 755, 1226]),
  ([-3568, -2783, 1388, -876, 843, 858], [916, 1081, 917, 261, 238, 679, 594]),
  ([2493, -36, -1145, -1111, 858], [908, 1140, 914, 850, 1238, 110, 111, 917, 1085, 860, 1126, 861, 851, 1143, 787, 915, 1137, 1080, 1219, 918, 936, 567, 228, 793, 124, 1242, 1118, 932, 235, 1050, 692, 678, 760, 755, 231, 1102, 1243, 1091, 761, 960, 227, 1028, 1216, 591]),
  ([-2493, -2766, 2221, 840, -1436], [1093, 668, 228, 1047]),
  ([-2783, 1385, -1725, -1145, 858], [1140, 917, 1085, 860, 1126, 851, 1219, 914, 1245, 936, 567, 228, 828, 1143, 1115, 876, 230, 1103, 984, 959, 1087, 238, 1016, 1024, 575, 996, 997, 826, 102, 1144, 1022, 226, 1011, 73, 21, 543, 104, 1021]),
  ([-1725, -1145, -1111, 858], [1140, 917, 1085, 860, 1126, 851, 1219, 914, 1245, 936, 567, 228, 1244, 988, 861, 1143, 916, 1081, 915, 1080, 918, 1240, 1246, 1114, 755, 231, 283, 1016, 1024, 996, 132, 575, 1087, 697, 81, 767, 226, 1112])
]

def rupTrace29 : List (List Int × List Nat) := [
  ([-3568, 587, -620, -2783, 1388, 858], [916, 1081, 917, 261, 238, 679, 542]),
  ([-1145, -1111, 858], [912, 1140, 914, 850, 1238, 917, 1143, 1085, 787, 915, 1137, 1080, 876, 103, 1219, 918, 828, 851, 860, 861, 1126, 1245, 936, 1244, 567, 988, 793, 124, 1247, 1118, 235, 1050, 692, 678, 760, 755, 231, 1102, 884, 1028, 515, 512, 996, 997, 826, 102, 1248, 1091, 761, 591, 227]),
  ([3568, 2222, 1725, -1111, 858], [914, 850, 1238, 1249, 1219, 917, 1143, 1118, 863, 936, 1057, 109, 988, 915, 1080, 235, 827, 918, 876, 787, 1216, 1091, 1225, 896, 960, 933, 1051, 457, 1028, 17, 692, 100, 761, 492, 510, 148, 639, 588, 124]),
  ([-2783, 1725, -1111, 858], [909, 1140, 914, 850, 1238, 1249, 1219, 917, 1143, 1118, 863, 936, 1057, 109, 988, 123, 820, 892, 790, 122, 916, 1081, 787, 915, 1137, 999, 872, 1250, 261, 255, 1102, 884, 1028, 513, 579, 537, 641, 16, 679, 826, 1051]),
  ([2222, 2783, 1725, 858], [913, 834, 915, 1080, 188, 917, 1143, 755, 736, 678, 839, 50]),
  ([1725, -1111, 858], [1140, 909, 1139, 1249, 820, 892, 790, 914, 850, 1238, 122, 787, 915, 1137, 1096, 917, 1143, 1080, 1219, 918, 876, 1118, 863, 752, 936, 85, 1056, 1057, 869, 109, 988, 1251, 1114, 1227, 1252, 848, 857, 809, 217, 1039, 933, 253, 666, 678, 17, 841, 260, 100, 726, 287, 1028, 515, 579, 998, 464, 1037, 134, 146, 511, 1059, 694, 55, 652, 920, 125, 562]),
  ([2493, -2222, -1111, 858], [909, 1139, 1253, 820, 892, 790, 914, 850, 1238, 122, 1219, 936, 1240, 1056, 666, 217]),
  ([-1675, -2222, -1111, 858], [909, 1139, 907, 1140, 913, 908, 914, 187, 1254, 668, 869, 918, 1093, 185, 696, 1131, 863, 864, 812, 915, 1080, 188, 57, 919, 857, 933, 820, 892, 790, 850, 1238, 122, 1219, 1000, 876, 217, 197, 1056, 927, 937, 355, 111, 1083, 1106, 1109, 671, 449, 234, 570, 885, 143, 1030, 940, 587, 100, 17]),
  ([-2222, -1966, -1111, 858], [909, 913, 907, 1140, 1142, 1139, 1253, 844, 1249, 820, 892, 790, 914, 850, 1238, 122, 917, 1143, 1113, 1219, 918, 876, 857, 187, 809, 1254, 1092, 1093, 668, 185, 869, 870, 871, 696, 1117, 1131, 842, 253, 1255, 666, 840, 841, 1042, 1032, 1116, 1107, 109, 1048, 100, 251, 937, 988, 794, 777, 565, 693, 285, 139, 1016, 492, 491, 147, 146, 650, 562, 252, 125, 89, 649, 691]),
  ([-2493, -584, 2783, -1111, 858], [909, 1140, 914, 850, 1238, 1249, 1219, 917, 1143, 1114, 1256, 1123, 937, 1057, 123, 16, 826, 1048, 47, 876, 100, 109, 988, 1085, 736, 820, 892, 790, 122, 1056, 216, 1126, 137, 839, 1253, 844, 918, 863, 1093, 667, 1087, 254, 218, 766, 693, 285, 1016, 493, 491, 149, 651, 572, 126]),
  ([-584, 2783, -1111, 858], [913, 909, 1140, 914, 850, 1238, 1249, 1219, 917, 1143, 1114, 1256, 1123, 937, 1057, 109, 988, 1085, 736, 820, 892, 790, 122, 1056, 216, 1126, 123, 137, 839, 915, 1080, 755, 1253, 844, 188, 918, 876, 16, 100, 826, 1048, 47, 1257, 283, 1016, 493, 491, 149, 222, 1087, 1160, 1159, 1144, 572, 126, 651, 693, 96, 766, 252, 218, 677]),
  ([2783, -1111, 858], [909, 1140, 1249, 820, 892, 790, 914, 850, 1238, 122, 917, 1143, 1085, 915, 1080, 1219, 999, 1114, 1256, 755, 1123, 736, 937, 1056, 1057, 216, 123, 1126, 1258, 17, 537, 934, 352, 207, 1093]),
  ([-2493, -2766, 584, -565, -1436], [1140, 869, 1093, 1245, 207, 17, 934]),
  ([2493, 584, -2783, -1725, 1145, -565, 570], [1140, 1032, 936, 1057, 17, 996, 934, 1024, 208, 959, 1103]),
  ([2766, -2783, -2239], [1126, 811, 870]),
  ([584, -1111, 858], [917, 1085, 1259, 1262, 1253, 1249, 914, 850, 1238, 1219, 1261, 1260])
]

def rupTrace30 : List (List Int × List Nat) := [
  ([-2493, -1111, 858], [909, 876, 1263, 100, 917, 1085, 1259, 1262, 869, 820, 892, 790, 914, 850, 1238, 122, 1143, 1115, 918, 1090, 1219, 863, 1093, 1094, 75, 839, 255, 667, 1091, 1127, 961, 218, 1030, 1056, 940, 586, 938, 144, 1120]),
  ([3568, -1111, 858], [909, 1139, 914, 850, 1238, 1249, 1219, 1264, 936, 1057, 109, 988, 1253, 1240, 666, 820, 892, 790, 122, 1056, 137, 876, 1263, 100, 984, 1225, 222, 896, 491, 457]),
  ([-1111, 858], [909, 1139, 916, 1081, 1219, 917, 914, 876, 820, 850, 892, 1238, 790, 122, 1249, 1253, 844, 1259, 1263, 100, 1264, 936, 1240, 1056, 1057, 666, 137, 123, 1265, 261, 255, 679, 1103, 641, 959, 491]),
  ([3022, 2493, 858], [1142, 1266, 917, 1143, 968, 959, 1118, 622, 1236, 843]),
  ([1966, 2493, 858], [1140, 916, 1081, 915, 1080, 1267, 81, 235, 210, 1266, 787, 1137, 1001, 999, 1102, 946, 1103, 633, 1039, 1051, 1038, 1050, 172, 826, 1075, 934, 995, 788, 881, 112, 436, 988, 884, 513, 514, 828, 851, 537, 1031, 793, 124]),
  ([1725, -2783, 2493, 858], [908, 787, 1268, 255, 1216, 1051, 872, 1266, 915, 1137, 1080, 1001, 918, 633, 692, 360, 946, 761, 717, 839, 1071, 672, 272, 199, 985, 927, 111]),
  ([-2783, 2493, 858], [908, 1268, 1267, 1266, 915, 1080, 1001, 872, 255, 1269, 719, 839, 1071, 943, 504, 272, 363, 948, 985, 761, 644, 111, 199, 928]),
  ([1180, -873, -1725, 2493, 858], [1140, 1139, 1270, 1227, 917, 1143, 1113, 915, 1080, 1267, 752, 86, 1266, 1001, 362, 364, 755, 1097, 197, 253, 397, 729, 841]),
  ([-36, -1725, 2493, 858], [1139, 1140, 908, 1142, 1267, 917, 1270, 1143, 1113, 915, 1080, 752, 86, 844, 679, 68, 845, 1219, 936, 1266, 111, 927, 1271, 1071, 622, 839, 843, 719, 1236, 730, 861, 873, 392, 1057, 749, 109, 658, 905, 857, 1049]),
  ([1710, -1725, 2493, 858], [1272, 988, 1270, 1266, 1236, 730, 283]),
  ([-1725, 2493, 858], [1139, 1140, 1142, 1270, 1227, 917, 1143, 1113, 915, 1080, 1267, 752, 86, 1266, 1001, 1272, 1273, 843, 622, 362, 272, 364, 985, 1097, 943, 253, 841, 729]),
  ([2493, 858], [1139, 908, 1266, 787, 915, 1137, 1080, 1001, 917, 914, 1268, 1270, 1227, 1274, 1252, 848, 809, 1039, 253, 678, 633, 360, 260, 367, 726, 841, 666, 1071, 197, 272, 927, 985, 111]),
  ([-873, 1385, 1180, 858], [1139, 914, 1275, 667, 666, 1093, 917, 1085, 1001, 196, 198, 1126, 1124, 254, 365, 766]),
  ([1385, 1180, 858], [912, 908, 1141, 913, 1275, 863, 864, 812, 1001, 364, 1098, 1266, 876, 103, 914, 943, 667, 1276, 927, 20, 111, 985, 273, 271, 274, 1083, 1109, 1124, 845, 218, 166, 629, 40, 1014, 1128, 947, 869, 1245, 636, 187, 1123, 255, 897, 961, 1120, 1130, 458, 1030, 181, 1076, 904, 122, 17, 586, 100, 144, 940]),
  ([1180, 858], [907, 1140, 918, 1275, 1093, 185, 696, 863, 864, 812, 1092, 917, 1143, 1113, 1001, 364, 1097, 1277, 839, 840, 841, 1094, 1116, 869, 251, 777, 1131, 365, 253, 1107]),
  ([858], [1142, 917, 1143, 1266, 1275, 1278, 1071, 622, 839, 842, 1094, 1117, 869])
]

def rupTrace31 : List (List Int × List Nat) := [
  ([-3568, -2271, -2495], [836, 1109, 1105, 261, 253, 1097, 78, 84, 258]),
  ([-1145, -924, -841], [1140, 851, 1031, 567, 124, 793]),
  ([3039, 2494, 1933, 3568, 2493, 1675, -1112], [1140, 1279, 984, 774, 425, 1052, 556, 826, 857, 788, 996, 995, 719, 952, 1095, 717, 210, 235, 896, 960, 554, 515, 1029, 1038, 112, 437, 987, 457, 1016, 33, 1281, 1067, 514, 1169, 436, 24, 881, 850]),
  ([-412, 326, -841, -1436, 908], [1140, 1279, 1052, 556, 788, 826, 1016, 1019, 33, 112, 1281, 1067, 1023, 1169, 436, 24, 881, 850]),
  ([1145, 1725, 326, -1436, 908, 1933, 3568, 1675], [1140, 1279, 1052, 556, 788, 857, 826, 1067, 1169, 24, 850, 881, 360, 944, 1038, 717, 112, 960, 436, 514]),
  ([924, -1436], [1279, 33, 32]),
  ([-1436, 1164, 908, 1933, -3022, 3568, 1675, -1112], [1279, 1052, 554, 826, 857, 995, 719, 1284, 1281, 1285]),
  ([-413, 889, -1163, 1693, 1725, 584, 1436, 1164, 1934, 3568, 2493], [912, 796, 1028, 515, 591, 817, 997, 894, 958, 279, 116, 1010, 1040, 506, 14, 103, 822, 880, 994, 1064, 541]),
  ([19, 618, -360, 889, 1693, 1934, 3568], [912, 878, 880, 591, 1064, 894, 958, 994, 506, 541, 14, 822]),
  ([-343, -1145, 1438, 1436, 1164, 1934, 3568, 2493, 1675], [1140, 908, 912, 984, 1097, 673, 59, 978, 861, 717, 851, 1031, 920, 561, 793, 124, 1053, 929, 111, 1216, 862, 828, 817, 997, 279, 116, 1010, 1040, 1288, 103, 506, 958, 591, 924, 993, 702, 886, 728, 519]),
  ([-1145, 1438, 1436, 1164, 1934, 3568, 2493, 1675], [1140, 908, 984, 1097, 673, 59, 978, 920, 796, 851, 861, 1031, 561, 717, 793, 124, 1053, 1216, 929, 111, 1289, 1013, 784, 508, 521, 958, 886, 591, 993]),
  ([861, 36, 1693, 842, -584, 1130, 1438, -860, 1436, 2494, 3568, 1675, -1128], [1142, 878, 924, 1026, 993, 100, 700, 702, 942, 886, 348, 521, 1006, 122, 560, 597, 141, 728, 849, 874, 1037, 746, 598]),
  ([1693, 842, 889, -584, 1130, 1438, 1436, 1934, 3568, 2493, 1675, -1128], [908, 1054, 984, 1097, 673, 920, 929, 111, 1291, 591, 578, 958, 122, 508, 1006]),
  ([-1693, -2510, 1934, 1675], [717, 1102, 809]),
  ([889, -584, 1130, 1438, 1436, 1934, 3568, 2493, 1675, -1180], [984, 1097, 673, 59, 978, 1293, 1073, 1049, 1292]),
  ([1934, -2495, 2493, -2254, -1385, -1180], [1279, 908, 912, 1140, 841, 1107, 1280, 984, 1109, 1105, 1121, 839, 1072, 74, 1097, 1282, 211, 236, 1286, 796, 673, 920, 59, 195, 978, 60, 1290, 1068, 1046, 1032, 1293, 1294, 826, 857, 20, 996, 934, 995, 16, 719, 932, 1013, 882, 788, 360, 202, 784, 850, 508, 875, 900, 434, 958, 100, 638, 112, 348, 531])
]

def rupTrace32 : List (List Int × List Nat) := [
  ([-889, -584, 1145, 3568, -2238, 2493, -2254, 1675, -1112], [1279, 908, 912, 1140, 1046, 1068, 984, 826, 857, 206, 20, 996, 934, 995, 16, 719, 1099, 932, 788, 1282, 202, 211, 1284, 796, 1013, 515, 360, 784, 960, 850, 279, 508, 717, 875, 900, 434, 958, 100, 638, 112, 348, 531]),
  ([565, 36, 838, 1436, 842, 2493], [1006, 434, 279]),
  ([2494, 1693, -1128, 842, -584, 1130, 36, -860, 1436, 861, 3568, 1675], [1291, 60, 425, 195]),
  ([1693, 838, 1436, 842, 874, -584, 1130, 3568, -2495, 2493, 1675, -1128], [908, 1142, 1109, 845, 797, 929, 58, 111, 920, 1297, 122, 560, 578, 878, 100, 348, 140, 1108, 872, 1099, 1298]),
  ([2494, -1693, 1436, 3568, -2238, 2493, 1675], [1139, 984, 1095, 752, 425, 673, 756, 86, 59, 872, 978, 717]),
  ([19, -90, 3024, 633, 2493], [880, 991, 609, 1036]),
  ([-2495, 2493, -2254, -1385, -1180], [1140, 1279, 1142, 841, 839, 1073, 1072, 1109, 1107, 1105, 1280, 984, 1295, 227, 1068, 1046, 1032, 1296, 1054, 1049, 1052, 1169, 1043, 1299, 1096, 1300, 1098, 83, 1099, 192, 848, 872, 58, 1108, 776, 920, 302, 385, 1301, 179, 1200, 100, 560, 475, 140]),
  ([-1693, 1710, -2751, 1132, 839, 2783, 3568, 1436, 2495, 2493, -2254, 1675], [1139, 977, 1095, 80, 259, 752, 1300, 815, 86, 867, 424, 97, 730, 701, 579, 924]),
  ([3024, 293, -1116, 842, -2222, -584, 3568, 1436, 2495, 2221, -2254, 1675, -1128], [908, 1140, 1142, 857, 1054, 872, 848, 828, 1070, 1068, 1094, 385, 703, 1007, 1006, 475, 476, 926, 111, 122, 1037, 146, 599, 628, 1113, 920, 560, 140, 1303, 578, 924, 1298, 701, 866, 867, 97]),
  ([1693, 838, 842, 874, -584, 3568, 1436, 2495, 2493, 1675, -1128], [908, 828, 1068, 1058, 797, 929, 58, 111, 920, 1297, 122, 578, 924, 1298, 701, 866, 867, 97]),
  ([-2222, -584, 3568, 1436, 2495, 2221, -2254, 1675, -1180], [1279, 1140, 1094, 1073, 848, 857, 872, 1054, 1049, 1169, 1043, 41, 1305, 1096, 776, 302, 1304, 1301, 100]),
  ([889, 1693, -584, 3568, 1436, 2495, 2493, 1675, -1180], [1279, 1073, 1054, 1049, 1169, 1305, 1043]),
  ([2238, -3022, -2254], [1105, 80, 1134]),
  ([-584, 3568, 1436, 2495, 2221, -2254, 1675, -1180], [1094, 977, 1308, 1072, 828, 1306, 1296, 1099, 1307, 1300]),
  ([3568, 1436, 2221, -2254, -1385, -1180], [1140, 839, 1094, 977, 1308, 1302, 1072, 1309, 1032, 851, 861, 226, 1031, 1099, 1282, 673, 236, 920, 195, 561, 60, 793, 1290, 124, 227, 1053, 82, 1216, 1089, 1063, 923, 926, 1061, 703, 761]),
  ([-343, 1693, 295, 1164, -2205, -1163, 1487, 584], [817, 997, 116, 1040, 506, 350, 282, 257])
]

def rupTrace33 : List (List Int × List Nat) := [
  ([343, -346, 1388], [1013, 784]),
  ([-295, -360, -90, 2494, 3039], [912, 14, 103, 822, 879, 991, 605, 1036]),
  ([889, -343, -1163, 1437, -90, -346, 1487, 2222, 584, 3039, -3568, -3022, 1675], [1099, 1010, 1313, 997, 116, 817, 923, 719, 1176, 1054, 1061, 1060, 1007, 235, 1040, 526, 445, 1311, 102, 717, 705, 926, 601, 602, 260, 755, 282, 238, 507, 542]),
  ([-343, -1163, 1675, 1437, -90, -346, 1487, 2222, 584, 3039, -3568, -3022], [1314, 996, 826]),
  ([584, 3039, -3568, 1436, 2493, -1385], [1140, 977, 796, 839, 1032, 851, 861, 1099, 673, 689, 386, 303, 920, 59, 561, 793, 1312, 1315]),
  ([2222, 20, 1147, 839, 652, -567, 874, -861, -840, 1130, 3039, -3568, 1436, 2493, 1675], [1139, 578, 977, 1176, 719, 1099, 717, 579, 673, 303, 59, 448, 446, 705, 926, 599, 736, 255, 641, 602, 1035, 528, 482, 822, 105, 438]),
  ([-90, 2511, 2271, 19, 633, 377, -2237, 2493, 1678], [880, 879, 1041, 991, 445, 1036, 1012, 604, 260, 729, 611, 538]),
  ([-343, -861, -1163, 3039, -3568, 1436, 2221, -1385, -1180], [1279, 839, 1094, 1316, 828, 1046, 1070, 1068, 977, 841, 1073, 817, 996, 998, 279, 826, 1054, 1049, 1061, 1007, 1006, 173, 122, 123, 578, 478, 106, 1317, 824, 848, 872, 146, 134, 476, 100, 877, 879, 576, 599, 59, 1114, 809, 253, 726, 1318, 305, 301, 260]),
  ([-861, -1163, 3039, -3568, 1436, 2221, -1385, -1180], [1279, 908, 839, 1094, 1316, 828, 1068, 977, 796, 841, 1073, 1319, 1312, 386, 279, 384, 855, 1097, 83, 1099, 253, 192, 857, 1049, 1061, 1169, 260, 1043, 388, 726, 578, 929, 122, 111, 434]),
  ([1693, 309, 838, 842, 874, 1130, 1436, 2493, -1128], [908, 929, 353, 111, 122, 1297]),
  ([-1163, 3039, -3568, 1436, 2221, -1385, -1180], [1279, 823, 819, 839, 1094, 1316, 828, 1046, 1070, 1068, 977, 841, 1073, 1320, 878, 923, 100, 688, 689, 855, 1097, 83, 1099, 253, 192, 857, 146, 1049, 476, 1169, 279, 1043, 12, 106, 1321, 1095, 726, 260, 388]),
  ([-346, 309, 842, 1130, -1128], [1006, 478, 122]),
  ([346, 2511, -2237, 1437, 1436, 2493], [384, 388, 260]),
  ([-3312, -1131, 839, -346, 2511, 2784, 633, 377, 2271, -2237, -584, 3039, 1436, 2493, 1678], [828, 1068, 977, 260, 301, 688, 1318, 923, 100, 475, 1037, 140, 579, 396, 749, 744, 68, 703, 143, 926, 606, 599, 604, 743, 1036, 939]),
  ([-2494, -1693, 1437, -860, 842, 3039, -3568, 1436, 2495, 2493, -1385, -1128], [1279, 1142, 1095, 1316, 828, 1046, 1068, 841, 839, 1097, 1099, 253, 824, 848, 873, 726, 1324, 1006, 1323, 122, 106, 560, 1325, 424, 305, 729, 1318, 100, 475, 1037, 140, 579, 924, 1026, 701, 269, 747, 607]),
  ([-1693, 1437, -860, 842, 889, 3039, -3568, 1436, 2495, 2493, -1385, -1128], [1279, 836, 1142, 1054, 1316, 828, 1046, 1068, 977, 841, 839, 1095, 77, 173, 1326, 689, 1149, 386, 303, 923, 122, 123, 1010, 1007, 1323, 560, 1313, 106, 1317, 824, 848, 872, 873, 1041, 445, 100, 475, 1037, 140, 579, 1103, 730, 809, 424, 253, 257, 1325])
]

def rupTrace34 : List (List Int × List Nat) := [
  ([889, 3039, -3568, 1436, 2495, 2221, -1385, -1180], [1279, 908, 823, 819, 1142, 1322, 839, 1094, 1316, 828, 1046, 1068, 1073, 1054, 1049, 1169, 41, 1043, 628, 920, 59, 1327, 929, 1321, 111, 106, 1297, 12, 122, 279, 578, 560, 878, 923, 924, 1026, 100, 689, 701, 475, 1099, 140, 848, 873, 1119, 747, 1037, 690, 607, 269]),
  ([1436, 2221, -2254, -1385, -1180], [839, 1094, 1302, 796, 977, 1308, 1310, 261, 1328, 826, 857, 996, 1099, 1312, 386]),
  ([1693, 3312, 1130, 839, -565, -3022, -1694, -3568, -1436, 1675], [1139, 912, 908, 823, 819, 1279, 1052, 826, 996, 20, 857, 666, 1285, 929, 882, 353, 12, 106, 1042, 1281, 554, 235, 956, 1079, 437, 381, 110, 740, 593, 238]),
  ([1114, 838], [1279, 1169, 24]),
  ([838, -3022, -2238, -3568, -1436, 1675], [1140, 912, 908, 836, 1279, 1052, 826, 996, 191, 78, 258, 953, 20, 556, 788, 857, 1285, 1238, 1331, 1067, 1281, 554, 235, 956, 1079, 1095, 929, 951, 882, 437, 112, 110, 935, 593, 212, 238, 772, 740, 381]),
  ([-3022, 1933, -1112, -2238, -3568, -1436, 1675], [1140, 1279, 1052, 826, 995, 556, 788, 857, 1285, 719, 1332, 850, 881, 360, 944, 1095, 717, 210, 235, 1038, 554, 112, 1281, 439, 436, 989, 514, 884]),
  ([3022, 326, 3039, -3568, -1436, 2493, 1675], [912, 908, 1279, 1052, 974, 1157, 826, 996, 20, 857, 959, 895, 775, 1025, 1017, 954, 736, 1118, 238, 844, 379, 497, 450, 594, 850, 437, 1238, 110]),
  ([-1112, 3039, -3568, -1436, 2493, 1675], [1279, 1139, 974, 666, 840, 1052, 826, 995, 1334, 1332, 1333, 850, 206, 945, 1116]),
  ([3039, -3568, -1436, 2493, 1675], [1140, 1279, 836, 1052, 826, 996, 556, 788, 857, 1285, 191, 974, 1335, 965, 1072, 968, 364, 210, 81, 1005, 37, 206, 1003, 1075, 112, 437, 882, 990, 717, 893]),
  ([-2237, -3022, 2238], [80, 79]),
  ([2238, 343, 2493], [1104, 1105, 953, 1134, 1129, 1337]),
  ([1694, 568, -3568, -2238], [912, 908, 836, 996, 20, 953, 930, 258, 855, 78]),
  ([-2494, 568, -3568, -2237, 2493], [912, 908, 1279, 933, 857, 20, 855, 1098, 191, 1007, 255, 384, 755]),
  ([874, 2494, 567, 3039, -3568, 1164, 2493], [1279, 1007, 1002, 386, 364, 1285, 554, 1336, 1281, 839, 1067, 1071, 1331, 850]),
  ([-1436, -841, 1933, 568, 3039, -3568, 908, -2237, 2493], [1140, 836, 1340, 933, 934, 788, 857, 996, 1285, 1336, 37, 1281, 839, 1067, 1024, 1331, 850, 1071, 943, 364, 995, 1005, 1003, 1075, 112, 437, 882, 987, 990, 283, 893, 260, 1211]),
  ([568, 3039, -3568, -2254, 1164, 908, -2237, 2493], [908, 912, 20, 933, 996, 206, 1340, 1341, 1053, 1342, 796, 386, 1312])
]

def rupTrace35 : List (List Int × List Nat) := [
  ([1145, -2752, 1130, 1675, -567, -565, 2494, 1436, 874, 3039, -3568, -2750, 652, -2237, 2493], [1142, 1139, 1279, 685, 921, 563, 130, 386, 407, 1065, 122, 478, 689, 923, 578, 560, 303, 1010, 1313, 888, 1046, 1034, 123, 106, 1317, 824, 848, 872, 873, 1041, 87, 445, 704, 100, 926, 475, 599, 140, 1037, 1114, 579, 809, 730, 253, 424, 726, 1325]),
  ([-841, 2495, 1437, -567, 2494, 889, 3039, -3568, -2750, 652, -2237, 2493], [1142, 1279, 1139, 1054, 1052, 1149, 407, 1065, 122, 1207, 685, 921, 560, 1045, 689, 923, 124, 42, 1069, 578, 1327, 415, 1344, 851, 29]),
  ([-1145, 1675, -1163, 1437, -343, -90, -346, 1487, 3039, -3568, -3022], [828, 861, 1315]),
  ([1675, 2495, 2494, 889, 3039, -3568, -2237, -3022], [1279, 1139, 1052, 685, 921, 863, 173, 752, 235, 1054, 1341, 673, 59, 1345, 562, 1149, 407, 1065, 122, 1207, 1051, 386, 1312, 689, 923, 303, 1346, 1068, 1344, 578, 415, 1327]),
  ([1145, 583, -1163, 295, -90, -346, -602, 1164], [1068, 1034, 475, 100, 116, 445, 1040]),
  ([3023, -2255, -863, 876, -1147, 2222, 1436, -3022], [863, 424, 601, 767, 1103, 231]),
  ([-863, 587, 876, -1147, 2222, 873, 1677, -2237, 22, 295, 1487, -3568, 3039, 1436, -3022], [602, 600, 1349, 260, 755, 282, 255, 238, 1103, 542, 507]),
  ([3039, 1436, 2494, -3022], [836, 1279, 1142, 863, 673, 59, 920, 888, 796, 974, 425, 1176, 689, 386, 303, 407, 78, 923, 1010, 1312, 1065, 258, 1313, 817, 996, 84, 1009, 826, 1054, 1149, 1061, 1060, 1007, 122, 235, 81, 1347, 1045, 560, 166, 128, 165, 137, 42, 1348, 828, 792, 1311, 997, 116, 1040, 526, 445, 102, 1350, 926, 703, 705, 760, 1102, 231]),
  ([-1966, 889, -1147, 2222, -3023, 1436], [230, 231, 1123, 755, 1061, 923, 924, 1089, 701, 765]),
  ([2237, -567, 618, -1147, 2223, 1438, -3039, 1436, 2494], [908, 912, 20, 826, 111, 1134, 1061, 1105, 878, 924, 993, 261, 103, 700, 886, 702, 764, 519, 1110, 232]),
  ([861, 3568, -2238, 36, 618, -1147, 2223, 1438, 1436, 2494], [912, 878, 924, 993, 103, 700, 702, 886, 764, 519, 232, 1110]),
  ([-349, 1693, -2238, 889, 618, -1145, -3039, 1436, 2493], [912, 261, 508, 506, 1010, 103, 879, 1288, 1063, 227, 82]),
  ([-567, 618, -1145, 1436, 2494, -3022], [1140, 912, 908, 673, 920, 851, 561, 862, 861, 1351, 195, 60, 814, 863, 59, 20, 111, 826, 1352, 1353, 1337, 261, 978, 1102, 1354, 1355, 958, 591, 227, 82, 761, 1063, 703, 926]),
  ([567, 874, -1147, 2222, -3023, -3039, 1437], [929, 930, 1095, 1104, 755, 261, 230, 978, 1102]),
  ([1164, -1145, -1675, 1436, 2494, -3022], [1279, 1140, 908, 851, 1031, 673, 920, 561, 793, 124, 1066, 26, 1045, 861, 828, 839, 1351, 814, 863, 59, 796, 1053, 1357, 111, 1356, 1040, 116, 997, 1338, 1312, 950, 261, 508, 521, 82, 958, 886, 219, 453, 1193]),
  ([-1164, -3039, -3022], [235, 236, 1134, 1105])
]

def rupTrace36 : List (List Int × List Nat) := [
  ([2238, -3022], [1105, 1337, 1134]),
  ([2237, -584, 1145, -1675], [1279, 1068, 839, 965, 1095, 963, 949, 1074, 790, 850, 996, 900, 826, 122, 1061, 1045, 878, 137, 100, 348]),
  ([861, 873, -839, 889, -346, -3039, 1436, 2494, -2238], [908, 912, 1054, 1007, 111, 261, 878, 923, 1027, 103, 1089, 948, 1009, 82, 646, 167, 1065, 1043, 583, 122, 455, 1006, 900, 894, 1049, 640]),
  ([838, 1180, 565, -617, 873, 36, -2237, 3568, 2494, 2493], [900, 902, 640, 1078, 661, 894, 761, 455, 167, 583]),
  ([-838, 889, 2222, 3568, 1436, 2493], [1279, 1043, 1206, 406]),
  ([-343, 293, 2222, -2237, 1130, -1675, 3568, 1436, 2494, 2493], [908, 1279, 912, 817, 996, 279, 826, 475, 1054, 137, 1007, 1045, 111, 128, 1364, 962, 1044, 790, 122, 1006, 1049, 875, 1363, 103, 1009]),
  ([565, 838, -1486, -2271, -22, 1130, -1675], [908, 903, 434, 900, 175, 111, 637, 927, 199]),
  ([889, -29, -1486, -2271, -22, 2222, -840, 1130, -1675, 3568, 1436, 2493], [1279, 453, 1054, 1364, 962, 1044, 790, 1366, 122, 109, 1045, 1193, 219]),
  ([343, -1675, 1436, 2494, -3022], [1279, 1139, 908, 912, 1140, 1351, 1360, 756, 1359, 1358, 863, 888, 1034, 1361, 752, 86, 872, 1046, 1068, 839, 261, 796, 1312, 950, 279, 508, 521, 82, 958, 886, 1367, 826, 20, 934, 16, 927, 208, 1366, 199, 1103, 850, 644, 505, 948]),
  ([-1675, 1436, 2494, -3022], [1139, 1279, 1142, 1351, 1360, 756, 261, 1359, 673, 920, 863, 888, 1358, 1068, 1034, 1361, 752, 86, 872, 1368, 817, 996, 1365, 279, 826, 100, 1054, 1364, 878, 879, 880, 1007, 962, 1044, 875, 1063, 1064, 128, 790, 122, 82, 1045, 560, 219, 42, 589, 116, 894, 1040, 456, 994, 445, 540, 118]),
  ([1130, 842, 839, -1128, 36, 1436, 2494, -3022], [1369, 863, 1360, 1351, 261, 1300, 1359, 673, 920, 195, 60, 888, 578, 923, 1298, 1089, 1034, 82, 1290, 227]),
  ([-1130, 889, 1436, 2494, -3022], [1139, 1369, 863, 1360, 1351, 261, 1300, 1054, 929, 1359, 673, 920, 195, 60, 796, 1068, 1069, 828, 1290, 1356, 227, 1040, 116, 82, 997, 1089, 1312, 923, 385, 1061, 761]),
  ([2271, 889, -3039, 1436, -3022], [1360, 261, 863, 82, 1089, 1063, 923, 926, 1061, 703, 761]),
  ([-839, -565, 889, 3568, 1436, 2493], [1279, 122, 1170, 1065, 848, 1331, 1364]),
  ([839, 889, 1436, 2494, -3022], [908, 1279, 1371, 1369, 863, 1360, 1351, 261, 1300, 1054, 929, 111, 1207, 1169, 1370, 1065]),
  ([1114, 889, 1693, 3568, 1436, 2494, 2493], [1279, 912, 646, 298, 406, 1331, 948, 986, 1206, 103, 848, 503, 1041])
]

def rupTrace37 : List (List Int × List Nat) := [
  ([889, 1436, 2494, -3022], [908, 1139, 1369, 863, 1360, 1351, 261, 1300, 756, 1054, 1055, 929, 111, 1374, 1373, 1031, 851, 1375, 1043, 900, 902, 434, 1297, 1074, 1078, 279, 1049, 752, 1008, 643, 640, 86, 906, 894, 872, 182, 455, 48, 584, 585, 664, 728, 135]),
  ([-839, -1112, 838, -1128, -889, 1675, 3568, -602, -3022], [908, 1360, 863, 122, 26, 900, 851, 1074, 1034, 1296, 81]),
  ([565, 839], [1031, 903, 851, 1068]),
  ([1436, 2494, -3022], [908, 912, 823, 819, 909, 1139, 1140, 1360, 863, 796, 888, 673, 920, 1351, 1359, 261, 1369, 1300, 1376, 826, 857, 1216, 20, 996, 719, 1053, 370, 882, 932, 505, 12, 202, 948, 646, 645, 1065, 820, 850, 892, 1377, 1378, 124, 1069, 353, 106, 1042, 561, 793]),
  ([-1164, 3568, 2494, -3022], [1279, 1379, 1052, 826, 996, 1360, 235, 236, 1095, 774, 952]),
  ([1675, -1693, 1164, 3568, -1436, -3022], [1140, 1279, 1052, 1360, 1095, 81, 206, 857, 826, 996, 556, 1157, 815, 863, 1211, 960, 1029, 210, 788, 1286, 719, 1075, 515, 893, 1038, 990, 112, 437]),
  ([-1693, 1164, 3568, -1436, -3022], [913, 1140, 1279, 834, 1360, 1052, 1157, 815, 826, 996, 857, 556, 189, 863, 1095, 1211, 960, 1381, 839, 50, 1024, 515, 392, 1103, 755, 208]),
  ([1388, 1726, 1725, 1111, 3568, 343], [505, 645, 948]),
  ([3568, 2494, -3022], [1140, 912, 908, 1279, 1379, 1052, 826, 996, 20, 556, 788, 857, 1285, 1360, 863, 1380, 554, 1281, 1067, 1331, 850, 1382, 952, 882, 944, 774, 995, 814, 211, 965, 1072, 755, 208, 1103, 932, 202, 1383, 1038, 112, 437, 985, 1005, 272]),
  ([2494, -3022], [1279, 1360, 863, 1379, 1052, 826, 996, 1384, 261, 1336, 839, 949, 210, 235, 81, 1343]),
  ([568, -3568, -3022], [908, 912, 1385, 855, 863, 20, 1340, 929, 1095]),
  ([2237, 343, -3568, -3022], [819, 823, 908, 1279, 1142, 863, 1385, 191, 796, 1312, 279, 12, 384, 1386, 826, 1097, 253, 866, 859, 855, 1095, 949, 1061, 929, 839, 841, 1316, 923, 1027, 111, 1099, 1107, 828, 848, 873, 1046, 106, 353, 1170, 434, 850, 1043, 944, 659, 985, 275, 262, 690, 401, 1119, 843]),
  ([1693, 343, -3568, -3022], [819, 823, 908, 1279, 912, 1139, 863, 1385, 191, 796, 1312, 279, 12, 1098, 255, 384, 1387, 755, 861, 1046, 106, 848, 260, 1386, 826, 1097, 253, 83, 192, 58, 920, 859, 855, 846, 929, 353, 111, 1170, 434, 850, 1043, 944, 298, 1169, 985, 986, 1049, 272, 103, 1004, 503, 165, 275, 563, 659, 130, 1107]),
  ([343, -3568, -3022], [1139, 1279, 908, 912, 1385, 1098, 255, 1097, 253, 863, 83, 192, 191, 796, 1312, 279, 384, 1387, 755, 1324, 848, 1388, 726, 841, 370, 217, 165, 197, 1045, 927, 1170, 111, 434, 850, 1071, 943, 891, 985, 986, 272, 103, 1004]),
  ([-838, -1675, -2237, -3568, -3022], [1279, 908, 912, 839, 1385, 855, 863, 191, 1389, 817, 279, 1007, 111, 1386, 826, 1098, 255, 850, 1043, 1071, 943, 891, 405, 985, 986, 755, 272, 103, 165, 1004]),
  ([-2222, 838, -1675, -346], [1279, 912, 962, 1044, 790, 217, 165, 1045, 1009, 122, 103, 875])
]

def rupTrace38 : List (List Int × List Nat) := [
  ([-295, -90, 3023, -360, 2493], [912, 103, 14, 879, 991, 822, 604, 1036]),
  ([565, 3023, 838, -3568, -3022], [1279, 908, 1385, 855, 863, 191, 1389, 817, 279, 1007, 111, 1386, 826, 901, 1297, 656, 1049]),
  ([-1147, 876, -1675, -2237, -3568, -3022], [1279, 1385, 846, 191, 863, 1098, 255, 1389, 817, 279, 1390, 1391, 755, 301, 1010, 1392, 445, 859, 962, 1044, 790, 1393, 122, 1045, 137, 475, 102, 1360, 81, 1009, 166, 688, 855, 1007, 128, 866, 231, 1350, 760, 926, 703]),
  ([-1675, -2237, -3568, -3022], [1279, 1140, 235, 1385, 855, 863, 191, 1389, 817, 279, 1007, 1010, 1386, 1098, 255, 83, 192, 58, 920, 859, 846, 1390, 962, 1044, 790, 1391, 755, 301, 1392, 445, 1393, 122, 1045, 137, 475, 100, 101, 17, 561, 526, 1394]),
  ([3023, -1693, -3568, -3022], [1139, 1279, 1142, 1385, 1097, 253, 855, 863, 191, 1389, 817, 279, 1007, 83, 192, 58, 920, 1095, 1395, 563, 130, 726, 888, 1099, 861, 1034, 873, 848, 824, 1386, 826, 866, 424, 405, 1065, 1043, 1393, 122, 560, 1325]),
  ([839, 1132, -583, 1725, 3312, 2495, -840, 2784, -346, -3022], [1279, 1142, 863, 1385, 191, 83, 192, 58, 920, 859, 478, 560, 579, 106, 140, 924, 1026, 269, 701, 607, 747]),
  ([-1693, -3568, -3022], [908, 1139, 1279, 1385, 855, 863, 191, 1389, 817, 279, 1007, 111, 1386, 826, 1097, 253, 83, 192, 58, 920, 888, 859, 1095, 1395, 1099, 563, 824, 848, 861, 873, 130, 1046, 1034, 1107, 726, 1396, 260, 729, 409, 305, 1065, 1043, 1318, 100, 475, 1037, 1397, 122, 902, 1297, 663, 181]),
  ([838, 1180, 565, 3312, 2495, 1693, 22, 618], [912, 875, 900, 103, 648, 506, 282]),
  ([-838, 3312, 2495, -3568, -3022], [1279, 908, 912, 1398, 1385, 855, 863, 191, 1389, 817, 279, 1007, 111, 1386, 826, 846, 850, 1043, 944, 298, 659, 985, 986, 275, 103, 503]),
  ([565, 838, 3312, 2495, 1693, -346, 22, 889, 618], [1006, 1399, 1049]),
  ([-3023, -2237, -3568, -3022], [1139, 1279, 1385, 1097, 253, 855, 863, 191, 1389, 817, 279, 1007, 83, 192, 58, 920, 1395, 563, 130, 1107, 888, 1099, 861, 1034, 1046, 873, 848, 1398, 1386, 826, 859, 846, 260, 729, 1400, 962, 1044, 790, 1401, 122, 578, 878, 100, 348, 1037, 1397]),
  ([-2237, -3568, -3022], [1279, 836, 1398, 863, 1385, 191, 1389, 817, 279, 1010, 846, 77, 1402, 424, 301, 257, 1392, 350]),
  ([2784, -1131, -3056, -2496, -3568, -3022], [1279, 1386, 826, 1403, 1061, 923, 1089, 878, 1398, 863, 1385, 191, 888, 859, 1119, 765, 140, 861, 348, 1034, 100]),
  ([-565, -1128, -3056, -2496, -3568, -3022], [1279, 1142, 1140, 1403, 1386, 863, 1385, 191, 83, 192, 58, 920, 1098, 122, 560, 1404, 873, 231, 1099, 561, 851, 17, 1361]),
  ([838, -3056, -2496, -3568, -3022], [1279, 1403, 965, 1044, 790, 1405, 1031, 900, 851, 1074]),
  ([1111, -2496, 2749, 2237, -2494], [1142, 963, 401, 839, 843, 1099, 1119, 873])
]

def rupTrace39 : List (List Int × List Nat) := [
  ([-2495, -617, -567, 2783, 2271, -860], [1139, 1107, 1123, 130, 165, 563]),
  ([-3312, -3568, -3022], [912, 1279, 1385, 191, 1386, 826, 1403, 1061, 924, 863, 83, 192, 58, 920, 1097, 253, 1098, 255, 855, 1389, 817, 279, 1007, 878, 103, 1009, 1408, 701, 923, 973, 262, 690, 1407, 1406, 850]),
  ([-2222, -3568, -3022], [912, 1139, 1279, 1385, 846, 1386, 826, 1389, 817, 863, 191, 279, 1398, 83, 192, 58, 920, 1097, 253, 1098, 255, 855, 1007, 1403, 1061, 878, 103, 1009, 1408, 1409, 1400, 1401, 973, 888, 859, 848, 861, 873, 165, 1046, 1034, 563, 100, 130, 348, 729, 1037, 1397, 1170]),
  ([-3568, -3022], [1279, 912, 1140, 863, 1385, 191, 83, 192, 58, 920, 1098, 1097, 855, 846, 253, 255, 1386, 826, 1389, 817, 279, 1007, 1398, 1403, 973, 1061, 878, 103, 1009, 1408, 1409, 1400, 1401, 1410, 1099, 1352, 561, 851, 17, 1361]),
  ([2495, 2222, -3022], [1140, 1279, 1142, 912, 863, 1385, 191, 83, 192, 58, 920, 866, 1176, 1411, 815, 424, 855, 1216, 1098, 1352, 561, 851, 1048, 794, 888, 1034, 1099, 1364, 867, 97, 859, 387, 304, 1010, 1179, 1373, 1045, 560, 137, 42, 475, 1348, 100, 14, 1181, 822]),
  ([1678, 617, 19, 873, 3568], [880, 1064, 878, 589, 540, 894, 994]),
  ([-295, -1129, -346, 2222, -3022], [1140, 1279, 912, 863, 1385, 191, 888, 83, 192, 58, 920, 866, 1176, 1411, 815, 424, 855, 1216, 1098, 1352, 561, 851, 1034, 859, 1099, 137, 475, 100, 1007, 128, 1010, 1361, 118, 14, 822, 1413, 219, 761, 302, 1301]),
  ([-1129, -346, 2222, -3022], [1140, 1279, 1385, 1099, 855, 1007, 128, 863, 191, 83, 192, 58, 920, 866, 1176, 1411, 815, 424, 1216, 1098, 1352, 561, 851, 888, 1034, 1361, 859, 846, 137, 475, 100, 878, 1414, 445, 456, 302, 894, 761, 589, 219]),
  ([-346, 2222, -3022], [1140, 908, 1279, 912, 863, 1385, 191, 83, 192, 58, 920, 866, 1176, 1411, 815, 424, 855, 1216, 1098, 1352, 561, 851, 1099, 888, 1034, 1361, 1364, 1007, 111, 128, 1415, 1045, 1373, 1006, 875, 900, 902, 1049, 103, 1078, 661, 1009, 761, 167, 637, 583, 894, 455]),
  ([2222, -3022], [1140, 823, 819, 1279, 1385, 191, 863, 866, 1176, 1411, 815, 424, 855, 1216, 83, 192, 58, 920, 888, 1098, 859, 1364, 1099, 1352, 561, 851, 1034, 1361, 1412, 1416, 279, 508, 385, 12, 817, 958, 761, 1366, 1373, 1045, 1196]),
  ([346, -1675, -3022], [1279, 908, 1142, 1417, 197, 927, 111, 863, 1385, 191, 1411, 855, 1216, 217, 1045, 1373, 872, 867, 866, 97, 279, 385, 387, 434, 776, 1108, 850, 843, 401]),
  ([-1675, -3022], [1279, 1385, 1098, 1417, 861, 1046, 179, 872, 867, 866, 1411, 97, 855, 1216, 191, 863, 217, 1045, 1418, 1200, 1391, 408, 1043]),
  ([1114, -346, -3022], [1279, 1385, 1098, 1417, 861, 1046, 179, 872, 867, 866, 1411, 97, 855, 1216, 191, 863, 1169, 408, 1207, 1200]),
  ([-2495, -346, -3022], [1279, 1142, 1140, 1385, 855, 1411, 1216, 1420, 1043, 1065, 1419, 1098, 1417, 861, 1046, 179, 863, 191, 888, 1034, 872, 848, 83, 192, 58, 920, 859, 1108, 1200, 1207, 560, 1299, 140, 1096, 475, 776, 100, 302, 1301]),
  ([-346, -3022], [1279, 1139, 1140, 863, 1385, 191, 83, 192, 58, 920, 1419, 563, 888, 1417, 861, 1034, 848, 867, 866, 1411, 97, 855, 1216, 859, 1007, 129, 1100, 1420, 1043, 1421, 701, 1179, 924, 1373, 1033, 1061, 578, 580, 752, 1096, 1309, 85, 869]),
  ([-3022], [1279, 823, 819, 1140, 863, 1385, 859, 866, 867, 1098, 191, 1411, 97, 1417, 861, 872, 1046, 179, 1419, 1422, 279, 385, 387, 12, 817, 776, 106, 1198, 1096, 353])
]

def rupTrace40 : List (List Int × List Nat) := [
  ([2237], [1423, 972]),
  ([1981], [1423, 981]),
  ([-1420], [1424, 913, 188]),
  ([22, 346, 3568], [1423, 1279, 984, 854, 1216, 1052, 897, 281, 459, 1130, 192]),
  ([346, 3568], [1423, 908, 1279, 912, 984, 854, 1216, 1052, 1092, 961, 897, 1132, 387, 1192, 1124, 1191, 1045, 172, 869, 1170, 1094, 839, 1427, 817, 518, 166, 198, 927, 111, 434, 850, 1043, 1071, 943, 891, 1169, 985, 986, 103, 1004, 274, 458, 1130, 181]),
  ([1385, -838, 3568], [1279, 1423, 912, 1132, 984, 854, 1216, 1052, 1043, 408, 1124, 850, 1428, 969, 891, 635, 986, 166, 103, 1009]),
  ([-838, 3568], [1423, 1279, 1142, 984, 854, 1216, 1052, 864, 812, 425, 1132, 850, 1043, 408, 1429, 839, 1099, 1094, 872, 869, 1108, 1131, 843, 403]),
  ([20, -22], [819, 823, 12]),
  ([-295, 296, -360], [912, 14]),
  ([-567, 568], [912, 908, 20]),
  ([838, 1114, -842], [1279, 24]),
  ([1114, 842], [1279, 1169]),
  ([840, -839, -1128], [908, 26]),
  ([-957, 893, -892], [1425, 36]),
  ([-906, 908, -924], [836, 37]),
  ([-957, 909, -908], [1424, 38])
]

def rupTrace41 : List (List Int × List Nat) := [
  ([-1196, 1148, 1147], [1140, 47]),
  ([1385, -1388], [1426, 834, 50]),
  ([-1452, 1419], [1426, 1139, 57]),
  ([2205, 2493], [836, 1424, 77]),
  ([2206, -2238, 2494], [836, 78]),
  ([3023, -3039], [1423, 812]),
  ([-3023, 3039], [1423, 813]),
  ([-3040, 3296, 3024], [1423, 93]),
  ([-19, -295], [912, 103]),
  ([-36, -567], [908, 111]),
  ([-892, -568], [1425, 133]),
  ([-1403, -1965], [907, 185]),
  ([-1419, -2221], [913, 186]),
  ([-1419, -2222], [913, 187]),
  ([-2477, -1435], [1279, 190]),
  ([-2494, -1436], [1279, 191])
]

def rupTrace42 : List (List Int × List Nat) := [
  ([-1437, -2510], [1279, 192]),
  ([-3312, -3023], [1424, 260]),
  ([1179, 330, 21], [1141, 271]),
  ([1435, 22, 346], [1141, 278]),
  ([445, 28], [1423, 885]),
  ([70, 1112], [909, 892]),
  ([156, 2493], [1423, 895]),
  ([189, 3568], [1423, 897]),
  ([891, 568], [1140, 934]),
  ([1213, 332], [1423, 947]),
  ([1385, 343, 1675], [1139, 370]),
  ([1435, 2752, 346], [1141, 383]),
  ([348, 1469], [1423, 957]),
  ([412, 2493], [1423, 959]),
  ([445, 3568], [1423, 961]),
  ([1385, 1675, 1111], [1139, 397])
]

def rupTrace43 : List (List Int × List Nat) := [
  ([1387, 2749, 1111], [1142, 401]),
  ([2751, 1387, 1111], [1142, 402]),
  ([2752, 1387, 1111], [1142, 403]),
  ([1180, 2493], [1423, 968]),
  ([1213, 3568], [1423, 969]),
  ([2752, 1385, 1675], [1139, 415]),
  ([1388, 1725], [1423, 971]),
  ([1436, 2493], [1423, 977]),
  ([1469, 3568], [1423, 980]),
  ([3568, 2493], [1423, 984]),
  ([601, -156], [1426, 992]),
  ([-876, 651, -567], [1139, 528]),
  ([-668, 584, 1147], [1140, 537]),
  ([838, 1111], [1279, 1044]),
  ([1129, 839], [1279, 1045]),
  ([1145, 840], [1279, 1046])
]

def rupTrace44 : List (List Int × List Nat) := [
  ([841, 1164, -1436], [1279, 554]),
  ([-1436, 889], [1279, 1052]),
  ([-1436, 891], [1140, 1279, 556]),
  ([1131, 839, -860], [1142, 560]),
  ([1147, 840, -860], [1140, 561]),
  ([841, 1163, -860], [1139, 562]),
  ([873, -860, 1675], [1139, 563]),
  ([1131, -924, 839], [1142, 565]),
  ([840, -924, 1147], [1140, 567]),
  ([-908, 957, -2238], [1423, 595]),
  ([2752, -864, 891], [1140, 608]),
  ([-1114, 1147, -1436], [1140, 616]),
  ([-1130, 1163], [1139, 1069]),
  ([-1116, 1129, 1675], [1139, 620]),
  ([1387, -1180, 1111], [1142, 622]),
  ([-1117, 2749, 1147], [1140, 632])
]

def rupTrace45 : List (List Int × List Nat) := [
  ([2751, -1119, 1147], [1140, 655]),
  ([2752, -1120, 1147], [1140, 660]),
  ([1385, 1675, -1436], [1139, 666]),
  ([1469, -1439], [1423, 1087]),
  ([-1440, 2752, 1403], [1140, 696]),
  ([2749, -1693], [1140, 1096]),
  ([2751, -1695], [1140, 1113]),
  ([1725, -1695], [1423, 1118]),
  ([2783, 2222, -3023], [1424, 755]),
  ([2751, -3039, -2238], [1139, 756]),
  ([2784, -3024, 2222], [1424, 760]),
  ([2271, -3024, 3568], [1424, 761]),
  ([2752, -3040, -2238], [1139, 762]),
  ([-2527, 2493], [1423, 1129]),
  ([-2544, 3296, 2493], [1423, 775]),
  ([-3056, 3568], [1423, 1132])
]

def rupTrace46 : List (List Int × List Nat) := [
  ([-1469, 1933, 889], [1423, 1144]),
  ([908, -907, 2493, 568], [1423, 1154]),
  ([-3024, 889], [1423, 1159]),
  ([-3296, 889, 2493], [1426, 1423, 1160]),
  ([2254, -412, -2221, 3040, 2495, 889, 3039], [1279, 1164]),
  ([-565, -839, 633], [1279, 1170]),
  ([1114, 2495, 1385, 889, 617, 36], [1279, 1171]),
  ([2254, 2766, -3056, 3040, 889, 3039], [1279, 1172]),
  ([-3296, 1114, 3039, 3056, 889], [1426, 1175]),
  ([-1966, 346, -2495, -2493, -3568, -1129], [1279, 1190]),
  ([2766, -2495, 346, 3568], [1279, 1191]),
  ([-838, 2222, -3024, 889, 3568], [1279, 1206]),
  ([2511, 2271, -90, 19, 633, 377, 2493, 1678], [1424, 1318]),
  ([2511, 346, 1437, 1436, 2493], [1424, 1324]),
  ([2511, 2271, 2784, -346, -584, -3312, 839, -1131, 633, 377, 3039, 1436, 2493, 1678], [1424, 1325]),
  ([568, -3568, -2494, 2493], [1424, 1340])
]

def rupTrace47 : List (List Int × List Nat) := [
  ([1933, 908, -1436, 568, -841, -3568, 3039, 2493], [1424, 1342]),
  ([-2254, 908, -3568, 568, 1164, 3039, 2493], [1424, 1343]),
  ([-2752, -565, 1130, -2750, -567, 1675, 2494, 1436, 874, 1145, -3568, 3039, 652, 2493], [1424, 1344]),
  ([-2750, -567, 1437, 652, 2494, 889, -841, -3568, 3039, 2495, 2493], [1424, 1345]),
  ([-617, 873, 838, 565, 1180, 36, 3568, 2494, 2493], [1424, 1363]),
  ([293, -1675, 2222, 1130, -343, 3568, 1436, 2494, 2493], [1424, 1365]),
  ([1675, 3568], [1481, 854, 1216, 1489, 864, 1445, 425, 1098, 1092, 1519, 1430, 867, 962, 1485, 790, 1182, 1124, 226, 1487, 179, 1109, 1428, 933, 132, 859, 1099, 1094, 1453, 869, 1442, 1131, 979, 919, 1477, 1505, 1498, 1032, 902, 880, 122, 100, 570, 475, 143]),
  ([2752, 3568], [1542, 1481, 854, 1216, 1489, 864, 1445, 425, 1098, 1092, 1519, 1430, 867, 962, 1485, 790, 1182, 1124, 226, 1487, 179, 1428, 933, 132, 859, 1505, 1498, 902, 880, 17, 122, 100, 1486, 475, 137]),
  ([-565, -19, 3568], [1542, 1481, 1092, 1519, 1430, 854, 1216, 1489, 864, 1445, 425, 867, 962, 1485, 790, 1182, 1124, 226, 1487, 1428, 859, 933, 17, 122, 100, 1486, 475, 137]),
  ([-19, 3568], [1542, 1519, 1481, 1430, 854, 1216, 1489, 864, 1445, 425, 867, 962, 1485, 790, 1182, 1124, 1428, 1480, 1448, 1009, 166, 1544, 1378, 899, 175, 626]),
  ([3568], [1481, 1519, 1480, 854, 864, 1216, 1445, 1489, 425, 867, 1428, 1007, 1430, 962, 1485, 790, 1182, 1124, 1542, 128, 1545, 877, 875, 573, 122, 218, 1486]),
  ([19, -346, -1675], [1546, 839, 1441, 1312, 996, 826, 1489, 1479, 864, 1445, 1093, 1092, 1522, 879, 986, 1063, 1461, 891, 850, 790, 1391, 875, 122, 1486, 216, 1126, 254, 228, 1447, 1185, 599, 1115, 75, 255, 1123, 1182, 1189, 96, 252]),
  ([1147, 840, -1114, 2221, 1436], [1479, 1092, 1487, 226, 1124, 1492, 792, 920, 921, 628, 61, 41, 647]),
  ([-1147, 2221, 889], [1489, 1479, 864, 1445, 974, 1093, 228, 229, 1166, 763]),
  ([839, -565, -346, -1675], [839, 1441, 1312, 996, 826, 1547, 1448, 1009, 164, 1549, 1185, 1489, 1054, 1486, 1207, 137, 1435, 1548, 475, 17, 100]),
  ([-565, -346, -1675], [1547, 1448, 1009, 164, 839, 1441, 1312, 996, 826, 1489, 1479, 864, 1445, 1093, 1092, 1550, 122, 1525, 1065, 172, 1331, 407, 1124, 850, 1122, 408, 964, 254, 766])
]

def rupTrace48 : List (List Int × List Nat) := [
  ([1114, 2495, 3296, -617, 1436, 3024, 1385], [1479, 1092, 864, 1331, 408, 850, 96, 964, 252, 766, 400, 166]),
  ([-346, -1675], [1546, 839, 1441, 1312, 996, 826, 1522, 1489, 1479, 864, 1092, 1093, 1445, 1547, 1448, 1009, 164, 165, 1551, 1149, 867, 1098, 1122, 255, 254, 1123, 1552, 1065, 1043, 1182, 1189, 96, 252]),
  ([2495, 838, 889, 3296, -1128, 1436, 346], [1479, 864, 1445, 1092, 865, 387, 1189, 96, 252]),
  ([-2766, -1114, 1436, -1675], [1546, 1065, 1553, 1479, 864, 1445, 386, 1098, 255, 1093, 869, 207, 254, 228, 1464, 1548, 826, 851, 1043, 1070, 1554, 1123, 1192, 165, 197, 1486, 927, 122, 1449, 875, 899, 291, 1448, 180, 1015, 628, 1468]),
  ([-1114, 1436, -1675], [1553, 1479, 864, 1445, 386, 1065, 1555, 1122, 856, 216, 196, 1043, 1486, 927, 122, 1449, 434, 280, 1459, 1128, 1454]),
  ([2766, 1436, -1675], [839, 1556, 1331, 850, 891, 986, 1448, 943, 1553, 1479, 864, 1445, 386, 1122, 856, 164, 196, 1004, 927, 1449, 985, 1526, 1458, 1109, 1128, 845, 629]),
  ([-2222, 1436, -1675], [1557, 869, 839, 1556, 1331, 850, 891, 986, 1448, 1479, 854, 1435, 1207, 175, 40, 1453, 165, 636, 1014, 1465]),
  ([1436, -1675], [1546, 1553, 839, 1479, 864, 865, 1092, 1093, 1445, 386, 1098, 255, 1556, 1331, 850, 964, 1557, 207, 254, 1464, 826, 1558, 1123, 387, 280, 1552, 96, 766, 817, 1526, 252, 1449, 373, 927, 198]),
  ([-1675], [839, 1559, 1489, 1490, 826, 856, 996, 1024, 950, 1469, 1126, 1093, 207]),
  ([-1436], [1546, 1560, 1489, 1490, 826, 856, 788, 996, 1094, 1521, 1338, 1336, 211]),
  ([-1388], [1561, 796]),
  ([2493], [1561, 1479]),
  ([1725], [1562, 1478]),
  ([-874], [1563, 854]),
  ([-3023], [1563, 864]),
  ([-3024], [1563, 865])
]

def rupTrace49 : List (List Int × List Nat) := [
  ([1933], [1563, 1092]),
  ([1965], [1563, 1093]),
  ([2221], [1563, 1560, 1094]),
  ([-3039], [1566, 1445]),
  ([-1403], [1569, 1451]),
  ([-633], [1570, 847]),
  ([-889], [1570, 856]),
  ([-1145], [1570, 860]),
  ([-2766], [1570, 869]),
  ([-2767], [1570, 870]),
  ([-2768], [1570, 871]),
  ([-1419], [1570, 1452]),
  ([2238], [1571, 974]),
  ([-618], [1573, 1041]),
  ([568], [1574, 933]),
  ([-906], [1574, 1055])
]

def rupTrace50 : List (List Int × List Nat) := [
  ([-1130], [1575, 1068]),
  ([-1162], [1575, 1070]),
  ([840], [1575, 1487]),
  ([-2783], [1577, 1576, 811]),
  ([-1452], [1579, 1442]),
  ([-892], [1582, 1450]),
  ([-1148], [1586, 1574, 1048]),
  ([-1147], [1586, 1569, 178]),
  ([859], [1588, 919]),
  ([-908], [1589, 1574, 789]),
  ([-1164], [1590, 1575, 794]),
  ([-1196], [1590, 1591, 1440]),
  ([2494, 617], [1561, 1571, 386, 303, 1010, 1009, 1313]),
  ([-346, 617, 2495], [1565, 1560, 1574, 1568, 1561, 1570, 1563, 1596, 867, 1007, 1009, 1448, 877, 986, 1494, 299, 129, 1065, 1043, 1100, 1182, 251, 1183]),
  ([617, 2495], [1561, 1571, 1580, 1576, 1591, 1586, 1584, 1573, 1596, 1101, 842, 1597, 387, 280, 1173, 777, 1431, 1510, 1473, 1504, 106, 850, 901, 354, 1525]),
  ([346, 1387, 2495], [1561, 1571, 1580, 1576, 1591, 1586, 1584, 1573, 387, 280, 1173, 777, 1431, 1510, 1473, 1504, 106, 850, 901, 354, 1525])
]

def rupTrace51 : List (List Int × List Nat) := [
  ([-1128, 838, 2495, -3056], [1580, 1571, 1563, 1570, 1561, 1183, 1173]),
  ([-1128, 838, 2495, 3040], [1561, 1574, 1563, 1182, 1600]),
  ([838, 3040, 2495], [962, 1485, 790, 1601]),
  ([-2494, 2495], [1574, 1561, 1571, 1580, 1576, 867, 1101, 842, 1602, 850, 1043, 1473, 408, 1173, 777]),
  ([838, -1128, 2495], [1571, 1580, 1567, 1601, 1447, 1155]),
  ([2495], [1561, 1571, 1574, 1603, 407, 1065, 1043, 1604]),
  ([-3056], [1605, 868]),
  ([2015], [1605, 1106]),
  ([1742], [1605, 1109]),
  ([1998], [1605, 1121]),
  ([2254], [1605, 1124]),
  ([-2271], [1605, 1546, 1280]),
  ([2222], [1605, 1587, 1123]),
  ([1710], [1605, 1587, 1108]),
  ([2477], [1605, 1576, 1128]),
  ([2239], [1606, 975])
]

def rupTrace52 : List (List Int × List Nat) := [
  ([-1150], [1607, 1546, 234]),
  ([-1389], [1608, 845]),
  ([-3296], [1610, 1568, 251]),
  ([1934], [1610, 1568, 1609, 74]),
  ([1678], [1611, 1605, 1107]),
  ([-377], [1612, 824]),
  ([-2784], [1612, 873]),
  ([-1387], [1613, 843]),
  ([-1435], [1614, 1454]),
  ([-3040], [1618, 1567, 1447]),
  ([-1385], [1620, 841]),
  ([343], [1626, 1560, 1466]),
  ([2752], [1626, 1560, 1477]),
  ([1111], [1626, 1560, 1471]),
  ([-22], [1627, 817]),
  ([-70], [1629, 820])
]

def rupTrace53 : List (List Int × List Nat) := [
  ([-582], [1629, 827]),
  ([-838], [1629, 850]),
  ([346], [1630, 1624, 1459]),
  ([1112], [1631, 1461]),
  ([1114], [1633, 1331]),
  ([360], [1634, 1010]),
  ([567], [1634, 1565, 1007]),
  ([569], [1634, 1583, 1008]),
  ([1128], [1635, 1629, 790]),
  ([-36], [1638, 1449]),
  ([-876], [1638, 1573, 1035]),
  ([-873], [1638, 1620, 130]),
  ([-907], [1639, 1612, 134]),
  ([-860], [1643, 1560, 1494]),
  ([19], [1645, 877]),
  ([1469], [1645, 920])
]

def rupTrace54 : List (List Int × List Nat) := [
  ([1471], [1645, 921]),
  ([1472], [1645, 922]),
  ([-412], [1645, 1016]),
  ([-295], [1646, 1448]),
  ([2494], [1648, 1561, 1571, 685]),
  ([617], [1651, 1634, 1009]),
  ([1966], [1652, 1098]),
  ([1709], [1652, 1576, 1101]),
  ([-1677], [1653, 1610, 166]),
  ([-891], [1654, 1582, 132]),
  ([-565], [1582, 1586, 1573, 1646, 1584, 1634, 1620, 17, 1525, 100, 1486, 475, 138]),
  ([839], [1658, 1378]),
  ([842], [1658, 1634, 1006]),
  ([1117], [1658, 1633, 900]),
  ([1116], [1658, 1633, 899]),
  ([1119], [1658, 1633, 901])
]

def rupTrace55 : List (List Int × List Nat) := [
  ([1120], [1658, 1633, 902]),
  ([841], [1658, 1641, 1585, 291]),
  ([-1129], [1659, 1620, 176]),
  ([-1180], [1660, 1574, 1049]),
  ([2749], [1661, 1591, 1503]),
  ([], [1662, 1666, 1560, 1501])
]

def tab0 : Array (Array (List Int)) := (certRows 49 cnf).toArray

def tab1 := extendCert tab0 rupTrace0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid0 : batchCheck (findCertRow tab0) 784 #[] rupTrace0 = true := by rfl

def tab2 := extendCert tab1 rupTrace1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid1 : batchCheck (findCertRow tab1) 800 #[] rupTrace1 = true := by rfl

def tab3 := extendCert tab2 rupTrace2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid2 : batchCheck (findCertRow tab2) 816 #[] rupTrace2 = true := by rfl

def tab4 := extendCert tab3 rupTrace3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid3 : batchCheck (findCertRow tab3) 832 #[] rupTrace3 = true := by rfl

def tab5 := extendCert tab4 rupTrace4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid4 : batchCheck (findCertRow tab4) 848 #[] rupTrace4 = true := by rfl

def tab6 := extendCert tab5 rupTrace5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid5 : batchCheck (findCertRow tab5) 864 #[] rupTrace5 = true := by rfl

def tab7 := extendCert tab6 rupTrace6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid6 : batchCheck (findCertRow tab6) 880 #[] rupTrace6 = true := by rfl

def tab8 := extendCert tab7 rupTrace7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid7 : batchCheck (findCertRow tab7) 896 #[] rupTrace7 = true := by rfl

def tab9 := extendCert tab8 rupTrace8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid8 : batchCheck (findCertRow tab8) 912 #[] rupTrace8 = true := by rfl

def tab10 := extendCert tab9 rupTrace9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid9 : batchCheck (findCertRow tab9) 928 #[] rupTrace9 = true := by rfl

def tab11 := extendCert tab10 rupTrace10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid10 : batchCheck (findCertRow tab10) 944 #[] rupTrace10 = true := by rfl

def tab12 := extendCert tab11 rupTrace11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid11 : batchCheck (findCertRow tab11) 960 #[] rupTrace11 = true := by rfl

def tab13 := extendCert tab12 rupTrace12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid12 : batchCheck (findCertRow tab12) 976 #[] rupTrace12 = true := by rfl

def tab14 := extendCert tab13 rupTrace13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid13 : batchCheck (findCertRow tab13) 992 #[] rupTrace13 = true := by rfl

def tab15 := extendCert tab14 rupTrace14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid14 : batchCheck (findCertRow tab14) 1008 #[] rupTrace14 = true := by rfl

def tab16 := extendCert tab15 rupTrace15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid15 : batchCheck (findCertRow tab15) 1024 #[] rupTrace15 = true := by rfl

def tab17 := extendCert tab16 rupTrace16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid16 : batchCheck (findCertRow tab16) 1040 #[] rupTrace16 = true := by rfl

def tab18 := extendCert tab17 rupTrace17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid17 : batchCheck (findCertRow tab17) 1056 #[] rupTrace17 = true := by rfl

def tab19 := extendCert tab18 rupTrace18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid18 : batchCheck (findCertRow tab18) 1072 #[] rupTrace18 = true := by rfl

def tab20 := extendCert tab19 rupTrace19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid19 : batchCheck (findCertRow tab19) 1088 #[] rupTrace19 = true := by rfl

def tab21 := extendCert tab20 rupTrace20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid20 : batchCheck (findCertRow tab20) 1104 #[] rupTrace20 = true := by rfl

def tab22 := extendCert tab21 rupTrace21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid21 : batchCheck (findCertRow tab21) 1120 #[] rupTrace21 = true := by rfl

def tab23 := extendCert tab22 rupTrace22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid22 : batchCheck (findCertRow tab22) 1136 #[] rupTrace22 = true := by rfl

def tab24 := extendCert tab23 rupTrace23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid23 : batchCheck (findCertRow tab23) 1152 #[] rupTrace23 = true := by rfl

def tab25 := extendCert tab24 rupTrace24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid24 : batchCheck (findCertRow tab24) 1168 #[] rupTrace24 = true := by rfl

def tab26 := extendCert tab25 rupTrace25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid25 : batchCheck (findCertRow tab25) 1184 #[] rupTrace25 = true := by rfl

def tab27 := extendCert tab26 rupTrace26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid26 : batchCheck (findCertRow tab26) 1200 #[] rupTrace26 = true := by rfl

def tab28 := extendCert tab27 rupTrace27

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid27 : batchCheck (findCertRow tab27) 1216 #[] rupTrace27 = true := by rfl

def tab29 := extendCert tab28 rupTrace28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid28 : batchCheck (findCertRow tab28) 1232 #[] rupTrace28 = true := by rfl

def tab30 := extendCert tab29 rupTrace29

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid29 : batchCheck (findCertRow tab29) 1248 #[] rupTrace29 = true := by rfl

def tab31 := extendCert tab30 rupTrace30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid30 : batchCheck (findCertRow tab30) 1264 #[] rupTrace30 = true := by rfl

def tab32 := extendCert tab31 rupTrace31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid31 : batchCheck (findCertRow tab31) 1280 #[] rupTrace31 = true := by rfl

def tab33 := extendCert tab32 rupTrace32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid32 : batchCheck (findCertRow tab32) 1296 #[] rupTrace32 = true := by rfl

def tab34 := extendCert tab33 rupTrace33

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid33 : batchCheck (findCertRow tab33) 1312 #[] rupTrace33 = true := by rfl

def tab35 := extendCert tab34 rupTrace34

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid34 : batchCheck (findCertRow tab34) 1328 #[] rupTrace34 = true := by rfl

def tab36 := extendCert tab35 rupTrace35

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid35 : batchCheck (findCertRow tab35) 1344 #[] rupTrace35 = true := by rfl

def tab37 := extendCert tab36 rupTrace36

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid36 : batchCheck (findCertRow tab36) 1360 #[] rupTrace36 = true := by rfl

def tab38 := extendCert tab37 rupTrace37

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid37 : batchCheck (findCertRow tab37) 1376 #[] rupTrace37 = true := by rfl

def tab39 := extendCert tab38 rupTrace38

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid38 : batchCheck (findCertRow tab38) 1392 #[] rupTrace38 = true := by rfl

def tab40 := extendCert tab39 rupTrace39

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid39 : batchCheck (findCertRow tab39) 1408 #[] rupTrace39 = true := by rfl

def tab41 := extendCert tab40 rupTrace40

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid40 : batchCheck (findCertRow tab40) 1424 #[] rupTrace40 = true := by rfl

def tab42 := extendCert tab41 rupTrace41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid41 : batchCheck (findCertRow tab41) 1440 #[] rupTrace41 = true := by rfl

def tab43 := extendCert tab42 rupTrace42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid42 : batchCheck (findCertRow tab42) 1456 #[] rupTrace42 = true := by rfl

def tab44 := extendCert tab43 rupTrace43

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid43 : batchCheck (findCertRow tab43) 1472 #[] rupTrace43 = true := by rfl

def tab45 := extendCert tab44 rupTrace44

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid44 : batchCheck (findCertRow tab44) 1488 #[] rupTrace44 = true := by rfl

def tab46 := extendCert tab45 rupTrace45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid45 : batchCheck (findCertRow tab45) 1504 #[] rupTrace45 = true := by rfl

def tab47 := extendCert tab46 rupTrace46

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid46 : batchCheck (findCertRow tab46) 1520 #[] rupTrace46 = true := by rfl

def tab48 := extendCert tab47 rupTrace47

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid47 : batchCheck (findCertRow tab47) 1536 #[] rupTrace47 = true := by rfl

def tab49 := extendCert tab48 rupTrace48

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid48 : batchCheck (findCertRow tab48) 1552 #[] rupTrace48 = true := by rfl

def tab50 := extendCert tab49 rupTrace49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid49 : batchCheck (findCertRow tab49) 1568 #[] rupTrace49 = true := by rfl

def tab51 := extendCert tab50 rupTrace50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid50 : batchCheck (findCertRow tab50) 1584 #[] rupTrace50 = true := by rfl

def tab52 := extendCert tab51 rupTrace51

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid51 : batchCheck (findCertRow tab51) 1600 #[] rupTrace51 = true := by rfl

def tab53 := extendCert tab52 rupTrace52

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid52 : batchCheck (findCertRow tab52) 1616 #[] rupTrace52 = true := by rfl

def tab54 := extendCert tab53 rupTrace53

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid53 : batchCheck (findCertRow tab53) 1632 #[] rupTrace53 = true := by rfl

def tab55 := extendCert tab54 rupTrace54

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid54 : batchCheck (findCertRow tab54) 1648 #[] rupTrace54 = true := by rfl

def tab56 := extendCert tab55 rupTrace55

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid55 : batchCheck (findCertRow tab55) 1664 #[] rupTrace55 = true := by rfl

theorem noAssignment (v : Nat → Bool)
    (h : ∀ c ∈ cnf, ∃ l ∈ c, v l.natAbs = decide (0 < l)) : False := by
  have s0 : ∀ block ∈ tab0, ∀ c ∈ block, rowHolds v c := by
    simpa [tab0] using certRows_sound v _ cnf h
  have s1 := extendCert_sound v tab0 rupTrace0 784 s0 valid0
  have s2 := extendCert_sound v tab1 rupTrace1 800 s1 valid1
  have s3 := extendCert_sound v tab2 rupTrace2 816 s2 valid2
  have s4 := extendCert_sound v tab3 rupTrace3 832 s3 valid3
  have s5 := extendCert_sound v tab4 rupTrace4 848 s4 valid4
  have s6 := extendCert_sound v tab5 rupTrace5 864 s5 valid5
  have s7 := extendCert_sound v tab6 rupTrace6 880 s6 valid6
  have s8 := extendCert_sound v tab7 rupTrace7 896 s7 valid7
  have s9 := extendCert_sound v tab8 rupTrace8 912 s8 valid8
  have s10 := extendCert_sound v tab9 rupTrace9 928 s9 valid9
  have s11 := extendCert_sound v tab10 rupTrace10 944 s10 valid10
  have s12 := extendCert_sound v tab11 rupTrace11 960 s11 valid11
  have s13 := extendCert_sound v tab12 rupTrace12 976 s12 valid12
  have s14 := extendCert_sound v tab13 rupTrace13 992 s13 valid13
  have s15 := extendCert_sound v tab14 rupTrace14 1008 s14 valid14
  have s16 := extendCert_sound v tab15 rupTrace15 1024 s15 valid15
  have s17 := extendCert_sound v tab16 rupTrace16 1040 s16 valid16
  have s18 := extendCert_sound v tab17 rupTrace17 1056 s17 valid17
  have s19 := extendCert_sound v tab18 rupTrace18 1072 s18 valid18
  have s20 := extendCert_sound v tab19 rupTrace19 1088 s19 valid19
  have s21 := extendCert_sound v tab20 rupTrace20 1104 s20 valid20
  have s22 := extendCert_sound v tab21 rupTrace21 1120 s21 valid21
  have s23 := extendCert_sound v tab22 rupTrace22 1136 s22 valid22
  have s24 := extendCert_sound v tab23 rupTrace23 1152 s23 valid23
  have s25 := extendCert_sound v tab24 rupTrace24 1168 s24 valid24
  have s26 := extendCert_sound v tab25 rupTrace25 1184 s25 valid25
  have s27 := extendCert_sound v tab26 rupTrace26 1200 s26 valid26
  have s28 := extendCert_sound v tab27 rupTrace27 1216 s27 valid27
  have s29 := extendCert_sound v tab28 rupTrace28 1232 s28 valid28
  have s30 := extendCert_sound v tab29 rupTrace29 1248 s29 valid29
  have s31 := extendCert_sound v tab30 rupTrace30 1264 s30 valid30
  have s32 := extendCert_sound v tab31 rupTrace31 1280 s31 valid31
  have s33 := extendCert_sound v tab32 rupTrace32 1296 s32 valid32
  have s34 := extendCert_sound v tab33 rupTrace33 1312 s33 valid33
  have s35 := extendCert_sound v tab34 rupTrace34 1328 s34 valid34
  have s36 := extendCert_sound v tab35 rupTrace35 1344 s35 valid35
  have s37 := extendCert_sound v tab36 rupTrace36 1360 s36 valid36
  have s38 := extendCert_sound v tab37 rupTrace37 1376 s37 valid37
  have s39 := extendCert_sound v tab38 rupTrace38 1392 s38 valid38
  have s40 := extendCert_sound v tab39 rupTrace39 1408 s39 valid39
  have s41 := extendCert_sound v tab40 rupTrace40 1424 s40 valid40
  have s42 := extendCert_sound v tab41 rupTrace41 1440 s41 valid41
  have s43 := extendCert_sound v tab42 rupTrace42 1456 s42 valid42
  have s44 := extendCert_sound v tab43 rupTrace43 1472 s43 valid43
  have s45 := extendCert_sound v tab44 rupTrace44 1488 s44 valid44
  have s46 := extendCert_sound v tab45 rupTrace45 1504 s45 valid45
  have s47 := extendCert_sound v tab46 rupTrace46 1520 s46 valid46
  have s48 := extendCert_sound v tab47 rupTrace47 1536 s47 valid47
  have s49 := extendCert_sound v tab48 rupTrace48 1552 s48 valid48
  have s50 := extendCert_sound v tab49 rupTrace49 1568 s49 valid49
  have s51 := extendCert_sound v tab50 rupTrace50 1584 s50 valid50
  have s52 := extendCert_sound v tab51 rupTrace51 1600 s51 valid51
  have s53 := extendCert_sound v tab52 rupTrace52 1616 s52 valid52
  have s54 := extendCert_sound v tab53 rupTrace53 1632 s53 valid53
  have s55 := extendCert_sound v tab54 rupTrace54 1648 s54 valid54
  have s56 := extendCert_sound v tab55 rupTrace55 1664 s55 valid55
  have hf := s56 _ (Array.mem_push.mpr (.inr rfl)) [] (by simp [rupTrace55])
  simpa [rowHolds] using hf

end OMA.E107

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 :=
  OMA.E107.ofUnsat OMA.E107.noAssignment
