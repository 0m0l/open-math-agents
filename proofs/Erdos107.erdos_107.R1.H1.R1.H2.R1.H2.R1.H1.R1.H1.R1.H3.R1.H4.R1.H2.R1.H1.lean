import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1`

Direct kernel-checked term-mode RUP refutation (234 learned clauses, 7463
unit-propagation steps) showing that no 16-element rank-3 signotope satisfying the case hypotheses
can avoid `cupCap6`. Uses no `native_decide`, no `sorry`, default heartbeats, and standard axioms only.
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (h : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

private def Mono (h : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (h a b c = h a c d → h a b d = h a b c) ∧
    (h a b d = h b c d → h a c d = h a b d) ∧
    (h a b c = h b c d → h a b d = h a b c)

private def CupCap6 (h : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

private lemma mono_of_packet {h : C} (hp : Packet h) : Mono h := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private structure Ctx where
  h : C
  hm : Mono h
  hnc : ¬ CupCap6 h
  p0 : h 6 7 8 = false
  p1 : h 7 8 9 = false
  p2 : h 5 6 7 = true
  p3 : h 8 9 10 = true
  p4 : ¬ (h 12 13 14 = true ∧ h 10 11 12 = true)
  p5 : ¬ (h 12 13 14 = true)
  p6 : h 6 9 11 = true
  p7 : ¬ (h 1 2 3 = true ∧ h 11 13 14 = true)
  p8 : ¬ (h 1 2 3 = true)
  p9 : ¬ (h 7 8 11 = true)
  p10 : ¬ (h 5 6 9 = true ∧ h 11 13 14 = true)
  p11 : h 5 6 9 = true
  p12 : h 6 9 12 = true ∧ h 2 4 7 = true

private abbrev T (g : Ctx) (a b c : Fin 16) : Prop := g.h a b c = true
private abbrev F (g : Ctx) (a b c : Fin 16) : Prop := g.h a b c = false

private lemma t {b : Bool} (h : b = false → False) : b = true := Bool.eq_true_of_not_eq_false h
private lemma f {b : Bool} (h : b = true → False) : b = false := Bool.eq_false_of_not_eq_true h

private lemma m1F (g : Ctx) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : F g a b c) (h2 : F g a c d) (h1 : T g a b d) : False := by
  have := (g.hm a b c d hab hbc hcd).1 (h0.trans h2.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma m1T (g : Ctx) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : T g a b c) (h2 : T g a c d) (h1 : F g a b d) : False := by
  have := (g.hm a b c d hab hbc hcd).1 (h0.trans h2.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma m2F (g : Ctx) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : F g a b d) (h3 : F g b c d) (h2 : T g a c d) : False := by
  have := (g.hm a b c d hab hbc hcd).2.1 (h1.trans h3.symm)
  rw [h1, h2] at this; exact Bool.noConfusion this

private lemma m2T (g : Ctx) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : T g a b d) (h3 : T g b c d) (h2 : F g a c d) : False := by
  have := (g.hm a b c d hab hbc hcd).2.1 (h1.trans h3.symm)
  rw [h1, h2] at this; exact Bool.noConfusion this

private lemma m3F (g : Ctx) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : F g a b c) (h3 : F g b c d) (h1 : T g a b d) : False := by
  have := (g.hm a b c d hab hbc hcd).2.2 (h0.trans h3.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma m3T (g : Ctx) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : T g a b c) (h3 : T g b c d) (h1 : F g a b d) : False := by
  have := (g.hm a b c d hab hbc hcd).2.2 (h0.trans h3.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma k5 (g : Ctx) (a b c d e : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : T g a b c) (h2 : T g b c d) (h3 : T g c d e) : False :=
  g.hnc (Or.inl ⟨a, b, c, d, e, hab, hbc, hcd, hde, h1, h2, h3⟩)

private lemma k6 (g : Ctx) (a b c d e f : Fin 16)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (h1 : F g a b c) (h2 : F g b c d) (h3 : F g c d e) (h4 : F g d e f) : False :=
  g.hnc (Or.inr (Or.inl ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, h1, h2, h3, h4⟩))

private lemma j44 (g : Ctx) (a b x y u v : Fin 16)
    (hax : a < x) (hxy : x < y) (hyb : y < b) (hau : a < u) (huv : u < v) (hvb : v < b)
    (h1 : T g a x y) (h2 : T g x y b) (h3 : F g a u v) (h4 : F g u v b) : False :=
  g.hnc (Or.inr (Or.inr (Or.inl ⟨a, b, x, y, u, v, hax, hxy, hyb, hau, huv, hvb, h1, h2, h3, h4⟩)))

private lemma j35 (g : Ctx) (a b x u v w : Fin 16)
    (hax : a < x) (hxb : x < b) (hau : a < u) (huv : u < v) (hvw : v < w) (hwb : w < b)
    (h1 : T g a x b) (h2 : F g a u v) (h3 : F g u v w) (h4 : F g v w b) : False :=
  g.hnc (Or.inr (Or.inr (Or.inr ⟨a, b, x, u, v, w, hax, hxb, hau, huv, hvw, hwb, h1, h2, h3, h4⟩)))

private lemma hu0_0 (g : Ctx) (x : T g 6 7 8) : False := Bool.noConfusion (x.symm.trans g.p0)
private lemma hu1_0 (g : Ctx) (x : T g 7 8 9) : False := Bool.noConfusion (x.symm.trans g.p1)
private lemma hu2_0 (g : Ctx) (x : F g 5 6 7) : False := Bool.noConfusion (x.symm.trans g.p2)
private lemma hu3_0 (g : Ctx) (x : F g 8 9 10) : False := Bool.noConfusion (x.symm.trans g.p3)
private lemma hn4 (g : Ctx) (x0 : T g 12 13 14) (x1 : T g 10 11 12) : False := g.p4 ⟨x0, x1⟩
private lemma hn5 (g : Ctx) (x0 : T g 12 13 14) : False := g.p5 x0
private lemma hu6_0 (g : Ctx) (x : F g 6 9 11) : False := Bool.noConfusion (x.symm.trans g.p6)
private lemma hn7 (g : Ctx) (x0 : T g 1 2 3) (x1 : T g 11 13 14) : False := g.p7 ⟨x0, x1⟩
private lemma hn8 (g : Ctx) (x0 : T g 1 2 3) : False := g.p8 x0
private lemma hn9 (g : Ctx) (x0 : T g 7 8 11) : False := g.p9 x0
private lemma hn10 (g : Ctx) (x0 : T g 5 6 9) (x1 : T g 11 13 14) : False := g.p10 ⟨x0, x1⟩
private lemma hu11_0 (g : Ctx) (x : F g 5 6 9) : False := Bool.noConfusion (x.symm.trans g.p11)
private lemma hu12_0 (g : Ctx) (x : F g 6 9 12) : False := Bool.noConfusion (x.symm.trans g.p12.1)
private lemma hu12_1 (g : Ctx) (x : F g 2 4 7) : False := Bool.noConfusion (x.symm.trans g.p12.2)

private lemma l0_1 : (0 : Fin 16) < 1 := by omega
private lemma l0_2 : (0 : Fin 16) < 2 := by omega
private lemma l0_3 : (0 : Fin 16) < 3 := by omega
private lemma l0_4 : (0 : Fin 16) < 4 := by omega
private lemma l0_5 : (0 : Fin 16) < 5 := by omega
private lemma l0_6 : (0 : Fin 16) < 6 := by omega
private lemma l0_9 : (0 : Fin 16) < 9 := by omega
private lemma l1_2 : (1 : Fin 16) < 2 := by omega
private lemma l1_3 : (1 : Fin 16) < 3 := by omega
private lemma l1_4 : (1 : Fin 16) < 4 := by omega
private lemma l1_5 : (1 : Fin 16) < 5 := by omega
private lemma l1_6 : (1 : Fin 16) < 6 := by omega
private lemma l1_9 : (1 : Fin 16) < 9 := by omega
private lemma l1_10 : (1 : Fin 16) < 10 := by omega
private lemma l2_3 : (2 : Fin 16) < 3 := by omega
private lemma l2_4 : (2 : Fin 16) < 4 := by omega
private lemma l2_5 : (2 : Fin 16) < 5 := by omega
private lemma l2_6 : (2 : Fin 16) < 6 := by omega
private lemma l2_7 : (2 : Fin 16) < 7 := by omega
private lemma l2_8 : (2 : Fin 16) < 8 := by omega
private lemma l2_9 : (2 : Fin 16) < 9 := by omega
private lemma l3_4 : (3 : Fin 16) < 4 := by omega
private lemma l3_5 : (3 : Fin 16) < 5 := by omega
private lemma l3_6 : (3 : Fin 16) < 6 := by omega
private lemma l3_7 : (3 : Fin 16) < 7 := by omega
private lemma l3_8 : (3 : Fin 16) < 8 := by omega
private lemma l3_9 : (3 : Fin 16) < 9 := by omega
private lemma l3_10 : (3 : Fin 16) < 10 := by omega
private lemma l3_11 : (3 : Fin 16) < 11 := by omega
private lemma l3_12 : (3 : Fin 16) < 12 := by omega
private lemma l3_14 : (3 : Fin 16) < 14 := by omega
private lemma l4_5 : (4 : Fin 16) < 5 := by omega
private lemma l4_6 : (4 : Fin 16) < 6 := by omega
private lemma l4_7 : (4 : Fin 16) < 7 := by omega
private lemma l4_8 : (4 : Fin 16) < 8 := by omega
private lemma l4_9 : (4 : Fin 16) < 9 := by omega
private lemma l4_10 : (4 : Fin 16) < 10 := by omega
private lemma l4_11 : (4 : Fin 16) < 11 := by omega
private lemma l4_12 : (4 : Fin 16) < 12 := by omega
private lemma l4_14 : (4 : Fin 16) < 14 := by omega
private lemma l4_15 : (4 : Fin 16) < 15 := by omega
private lemma l5_6 : (5 : Fin 16) < 6 := by omega
private lemma l5_7 : (5 : Fin 16) < 7 := by omega
private lemma l5_8 : (5 : Fin 16) < 8 := by omega
private lemma l5_9 : (5 : Fin 16) < 9 := by omega
private lemma l5_10 : (5 : Fin 16) < 10 := by omega
private lemma l5_11 : (5 : Fin 16) < 11 := by omega
private lemma l5_12 : (5 : Fin 16) < 12 := by omega
private lemma l6_7 : (6 : Fin 16) < 7 := by omega
private lemma l6_8 : (6 : Fin 16) < 8 := by omega
private lemma l6_9 : (6 : Fin 16) < 9 := by omega
private lemma l6_10 : (6 : Fin 16) < 10 := by omega
private lemma l6_11 : (6 : Fin 16) < 11 := by omega
private lemma l6_12 : (6 : Fin 16) < 12 := by omega
private lemma l6_13 : (6 : Fin 16) < 13 := by omega
private lemma l6_14 : (6 : Fin 16) < 14 := by omega
private lemma l6_15 : (6 : Fin 16) < 15 := by omega
private lemma l7_8 : (7 : Fin 16) < 8 := by omega
private lemma l7_9 : (7 : Fin 16) < 9 := by omega
private lemma l7_10 : (7 : Fin 16) < 10 := by omega
private lemma l7_11 : (7 : Fin 16) < 11 := by omega
private lemma l7_12 : (7 : Fin 16) < 12 := by omega
private lemma l7_13 : (7 : Fin 16) < 13 := by omega
private lemma l8_9 : (8 : Fin 16) < 9 := by omega
private lemma l8_10 : (8 : Fin 16) < 10 := by omega
private lemma l8_11 : (8 : Fin 16) < 11 := by omega
private lemma l8_12 : (8 : Fin 16) < 12 := by omega
private lemma l8_13 : (8 : Fin 16) < 13 := by omega
private lemma l9_10 : (9 : Fin 16) < 10 := by omega
private lemma l9_11 : (9 : Fin 16) < 11 := by omega
private lemma l9_12 : (9 : Fin 16) < 12 := by omega
private lemma l9_13 : (9 : Fin 16) < 13 := by omega
private lemma l9_14 : (9 : Fin 16) < 14 := by omega
private lemma l9_15 : (9 : Fin 16) < 15 := by omega
private lemma l10_11 : (10 : Fin 16) < 11 := by omega
private lemma l10_12 : (10 : Fin 16) < 12 := by omega
private lemma l10_13 : (10 : Fin 16) < 13 := by omega
private lemma l10_14 : (10 : Fin 16) < 14 := by omega
private lemma l10_15 : (10 : Fin 16) < 15 := by omega
private lemma l11_12 : (11 : Fin 16) < 12 := by omega
private lemma l11_13 : (11 : Fin 16) < 13 := by omega
private lemma l11_14 : (11 : Fin 16) < 14 := by omega
private lemma l11_15 : (11 : Fin 16) < 15 := by omega
private lemma l12_13 : (12 : Fin 16) < 13 := by omega
private lemma l12_14 : (12 : Fin 16) < 14 := by omega
private lemma l12_15 : (12 : Fin 16) < 15 := by omega
private lemma l13_14 : (13 : Fin 16) < 14 := by omega
private lemma l13_15 : (13 : Fin 16) < 15 := by omega
private lemma l14_15 : (14 : Fin 16) < 15 := by omega

private lemma o0 (g:Ctx):F g 0 1 3→F g 1 2 3→T g 0 2 3→False:=m2F g 0 1 2 3 l0_1 l1_2 l2_3
private lemma o1 (g:Ctx):F g 0 1 2→F g 1 2 3→T g 0 1 3→False:=m3F g 0 1 2 3 l0_1 l1_2 l2_3
private lemma o2 (g:Ctx):F g 0 1 2→F g 0 2 4→T g 0 1 4→False:=m1F g 0 1 2 4 l0_1 l1_2 l2_4
private lemma o3 (g:Ctx):T g 0 1 5→T g 1 2 5→F g 0 2 5→False:=m2T g 0 1 2 5 l0_1 l1_2 l2_5
private lemma o4 (g:Ctx):T g 0 1 2→T g 1 2 5→F g 0 1 5→False:=m3T g 0 1 2 5 l0_1 l1_2 l2_5
private lemma o5 (g:Ctx):F g 0 1 3→F g 0 3 4→T g 0 1 4→False:=m1F g 0 1 3 4 l0_1 l1_3 l3_4
private lemma o6 (g:Ctx):F g 0 1 3→F g 0 3 9→T g 0 1 9→False:=m1F g 0 1 3 9 l0_1 l1_3 l3_9
private lemma o7 (g:Ctx):F g 0 1 3→F g 1 3 9→T g 0 1 9→False:=m3F g 0 1 3 9 l0_1 l1_3 l3_9
private lemma o8 (g:Ctx):F g 0 1 3→F g 1 3 12→T g 0 1 12→False:=m3F g 0 1 3 12 l0_1 l1_3 l3_12
private lemma o9 (g:Ctx):T g 0 1 4→T g 0 4 5→F g 0 1 5→False:=m1T g 0 1 4 5 l0_1 l1_4 l4_5
private lemma o10 (g:Ctx):F g 0 1 4→F g 0 4 6→T g 0 1 6→False:=m1F g 0 1 4 6 l0_1 l1_4 l4_6
private lemma o11 (g:Ctx):F g 0 1 4→F g 0 4 9→T g 0 1 9→False:=m1F g 0 1 4 9 l0_1 l1_4 l4_9
private lemma o12 (g:Ctx):F g 0 1 4→F g 1 4 9→T g 0 1 9→False:=m3F g 0 1 4 9 l0_1 l1_4 l4_9
private lemma o13 (g:Ctx):F g 0 1 10→F g 1 4 10→T g 0 4 10→False:=m2F g 0 1 4 10 l0_1 l1_4 l4_10
private lemma o14 (g:Ctx):F g 0 1 4→F g 1 4 10→T g 0 1 10→False:=m3F g 0 1 4 10 l0_1 l1_4 l4_10
private lemma o15 (g:Ctx):F g 0 1 6→F g 1 6 9→T g 0 1 9→False:=m3F g 0 1 6 9 l0_1 l1_6 l6_9
private lemma o16 (g:Ctx):F g 0 1 6→F g 1 6 10→T g 0 1 10→False:=m3F g 0 1 6 10 l0_1 l1_6 l6_10
private lemma o17 (g:Ctx):F g 0 1 12→F g 1 9 12→T g 0 9 12→False:=m2F g 0 1 9 12 l0_1 l1_9 l9_12
private lemma o18 (g:Ctx):T g 0 2 3→T g 0 3 4→F g 0 2 4→False:=m1T g 0 2 3 4 l0_2 l2_3 l3_4
private lemma o19 (g:Ctx):F g 0 2 4→F g 2 3 4→T g 0 3 4→False:=m2F g 0 2 3 4 l0_2 l2_3 l3_4
private lemma o20 (g:Ctx):F g 0 2 3→F g 2 3 4→T g 0 2 4→False:=m3F g 0 2 3 4 l0_2 l2_3 l3_4
private lemma o21 (g:Ctx):T g 0 2 3→T g 2 3 4→F g 0 2 4→False:=m3T g 0 2 3 4 l0_2 l2_3 l3_4
private lemma o22 (g:Ctx):T g 0 2 3→T g 2 3 5→F g 0 2 5→False:=m3T g 0 2 3 5 l0_2 l2_3 l3_5
private lemma o23 (g:Ctx):T g 0 2 4→T g 2 4 5→F g 0 2 5→False:=m3T g 0 2 4 5 l0_2 l2_4 l4_5
private lemma o24 (g:Ctx):F g 0 2 4→F g 0 4 6→T g 0 2 6→False:=m1F g 0 2 4 6 l0_2 l2_4 l4_6
private lemma o25 (g:Ctx):T g 0 2 4→T g 0 4 7→F g 0 2 7→False:=m1T g 0 2 4 7 l0_2 l2_4 l4_7
private lemma o26 (g:Ctx):T g 0 2 4→T g 2 4 7→F g 0 2 7→False:=m3T g 0 2 4 7 l0_2 l2_4 l4_7
private lemma o27 (g:Ctx):T g 0 2 10→T g 2 4 10→F g 0 4 10→False:=m2T g 0 2 4 10 l0_2 l2_4 l4_10
private lemma o28 (g:Ctx):T g 0 2 4→T g 2 4 10→F g 0 2 10→False:=m3T g 0 2 4 10 l0_2 l2_4 l4_10
private lemma o29 (g:Ctx):F g 0 2 5→F g 0 5 6→T g 0 2 6→False:=m1F g 0 2 5 6 l0_2 l2_5 l5_6
private lemma o30 (g:Ctx):T g 0 3 6→T g 3 6 7→F g 0 3 7→False:=m3T g 0 3 6 7 l0_3 l3_6 l6_7
private lemma o31 (g:Ctx):F g 0 3 6→F g 3 6 9→T g 0 3 9→False:=m3F g 0 3 6 9 l0_3 l3_6 l6_9
private lemma o32 (g:Ctx):F g 0 4 6→F g 4 6 9→T g 0 4 9→False:=m3F g 0 4 6 9 l0_4 l4_6 l6_9
private lemma o33 (g:Ctx):T g 0 4 10→T g 4 9 10→F g 0 9 10→False:=m2T g 0 4 9 10 l0_4 l4_9 l9_10
private lemma o34 (g:Ctx):F g 0 9 10→F g 9 10 11→T g 0 9 11→False:=m3F g 0 9 10 11 l0_9 l9_10 l10_11
private lemma o35 (g:Ctx):F g 1 2 3→F g 1 3 4→T g 1 2 4→False:=m1F g 1 2 3 4 l1_2 l2_3 l3_4
private lemma o36 (g:Ctx):F g 1 2 4→F g 2 3 4→T g 1 3 4→False:=m2F g 1 2 3 4 l1_2 l2_3 l3_4
private lemma o37 (g:Ctx):F g 1 2 3→F g 2 3 4→T g 1 2 4→False:=m3F g 1 2 3 4 l1_2 l2_3 l3_4
private lemma o38 (g:Ctx):F g 1 2 3→F g 1 3 5→T g 1 2 5→False:=m1F g 1 2 3 5 l1_2 l2_3 l3_5
private lemma o39 (g:Ctx):F g 1 2 3→F g 1 3 6→T g 1 2 6→False:=m1F g 1 2 3 6 l1_2 l2_3 l3_6
private lemma o40 (g:Ctx):F g 1 2 6→F g 2 3 6→T g 1 3 6→False:=m2F g 1 2 3 6 l1_2 l2_3 l3_6
private lemma o41 (g:Ctx):F g 1 2 3→F g 2 3 7→T g 1 2 7→False:=m3F g 1 2 3 7 l1_2 l2_3 l3_7
private lemma o42 (g:Ctx):F g 1 2 3→F g 1 3 9→T g 1 2 9→False:=m1F g 1 2 3 9 l1_2 l2_3 l3_9
private lemma o43 (g:Ctx):F g 1 2 9→F g 2 3 9→T g 1 3 9→False:=m2F g 1 2 3 9 l1_2 l2_3 l3_9
private lemma o44 (g:Ctx):F g 1 2 3→F g 2 3 9→T g 1 2 9→False:=m3F g 1 2 3 9 l1_2 l2_3 l3_9
private lemma o45 (g:Ctx):T g 1 2 4→T g 1 4 5→F g 1 2 5→False:=m1T g 1 2 4 5 l1_2 l2_4 l4_5
private lemma o46 (g:Ctx):T g 1 2 4→T g 2 4 5→F g 1 2 5→False:=m3T g 1 2 4 5 l1_2 l2_4 l4_5
private lemma o47 (g:Ctx):F g 1 2 4→F g 1 4 6→T g 1 2 6→False:=m1F g 1 2 4 6 l1_2 l2_4 l4_6
private lemma o48 (g:Ctx):T g 1 2 4→T g 1 4 7→F g 1 2 7→False:=m1T g 1 2 4 7 l1_2 l2_4 l4_7
private lemma o49 (g:Ctx):T g 1 2 4→T g 2 4 7→F g 1 2 7→False:=m3T g 1 2 4 7 l1_2 l2_4 l4_7
private lemma o50 (g:Ctx):F g 1 2 5→F g 1 5 6→T g 1 2 6→False:=m1F g 1 2 5 6 l1_2 l2_5 l5_6
private lemma o51 (g:Ctx):F g 1 2 5→F g 2 5 7→T g 1 2 7→False:=m3F g 1 2 5 7 l1_2 l2_5 l5_7
private lemma o52 (g:Ctx):F g 1 2 5→F g 1 5 9→T g 1 2 9→False:=m1F g 1 2 5 9 l1_2 l2_5 l5_9
private lemma o53 (g:Ctx):F g 1 3 4→F g 1 4 6→T g 1 3 6→False:=m1F g 1 3 4 6 l1_3 l3_4 l4_6
private lemma o54 (g:Ctx):F g 1 3 4→F g 3 4 6→T g 1 3 6→False:=m3F g 1 3 4 6 l1_3 l3_4 l4_6
private lemma o55 (g:Ctx):T g 1 3 4→T g 1 4 7→F g 1 3 7→False:=m1T g 1 3 4 7 l1_3 l3_4 l4_7
private lemma o56 (g:Ctx):F g 1 3 4→F g 3 4 9→T g 1 3 9→False:=m3F g 1 3 4 9 l1_3 l3_4 l4_9
private lemma o57 (g:Ctx):F g 1 3 5→F g 1 5 6→T g 1 3 6→False:=m1F g 1 3 5 6 l1_3 l3_5 l5_6
private lemma o58 (g:Ctx):T g 1 3 6→T g 3 6 7→F g 1 3 7→False:=m3T g 1 3 6 7 l1_3 l3_6 l6_7
private lemma o59 (g:Ctx):F g 1 3 6→F g 1 6 9→T g 1 3 9→False:=m1F g 1 3 6 9 l1_3 l3_6 l6_9
private lemma o60 (g:Ctx):F g 1 3 9→F g 3 6 9→T g 1 6 9→False:=m2F g 1 3 6 9 l1_3 l3_6 l6_9
private lemma o61 (g:Ctx):F g 1 3 6→F g 3 6 9→T g 1 3 9→False:=m3F g 1 3 6 9 l1_3 l3_6 l6_9
private lemma o62 (g:Ctx):F g 1 4 6→F g 1 6 9→T g 1 4 9→False:=m1F g 1 4 6 9 l1_4 l4_6 l6_9
private lemma o63 (g:Ctx):F g 1 4 9→F g 4 6 9→T g 1 6 9→False:=m2F g 1 4 6 9 l1_4 l4_6 l6_9
private lemma o64 (g:Ctx):F g 1 4 6→F g 4 6 9→T g 1 4 9→False:=m3F g 1 4 6 9 l1_4 l4_6 l6_9
private lemma o65 (g:Ctx):T g 1 4 10→T g 4 9 10→F g 1 9 10→False:=m2T g 1 4 9 10 l1_4 l4_9 l9_10
private lemma o66 (g:Ctx):T g 1 5 9→T g 5 6 9→F g 1 6 9→False:=m2T g 1 5 6 9 l1_5 l5_6 l6_9
private lemma o67 (g:Ctx):F g 1 9 10→F g 9 10 11→T g 1 9 11→False:=m3F g 1 9 10 11 l1_9 l9_10 l10_11
private lemma o68 (g:Ctx):F g 2 3 4→F g 2 4 6→T g 2 3 6→False:=m1F g 2 3 4 6 l2_3 l3_4 l4_6
private lemma o69 (g:Ctx):T g 2 3 4→T g 2 4 6→F g 2 3 6→False:=m1T g 2 3 4 6 l2_3 l3_4 l4_6
private lemma o70 (g:Ctx):T g 2 3 6→T g 3 4 6→F g 2 4 6→False:=m2T g 2 3 4 6 l2_3 l3_4 l4_6
private lemma o71 (g:Ctx):T g 2 3 4→T g 3 4 6→F g 2 3 6→False:=m3T g 2 3 4 6 l2_3 l3_4 l4_6
private lemma o72 (g:Ctx):T g 2 3 4→T g 2 4 7→F g 2 3 7→False:=m1T g 2 3 4 7 l2_3 l3_4 l4_7
private lemma o73 (g:Ctx):F g 2 3 4→F g 3 4 9→T g 2 3 9→False:=m3F g 2 3 4 9 l2_3 l3_4 l4_9
private lemma o74 (g:Ctx):T g 2 3 4→T g 2 4 10→F g 2 3 10→False:=m1T g 2 3 4 10 l2_3 l3_4 l4_10
private lemma o75 (g:Ctx):F g 2 3 4→F g 3 4 11→T g 2 3 11→False:=m3F g 2 3 4 11 l2_3 l3_4 l4_11
private lemma o76 (g:Ctx):F g 2 3 5→F g 2 5 6→T g 2 3 6→False:=m1F g 2 3 5 6 l2_3 l3_5 l5_6
private lemma o77 (g:Ctx):T g 2 3 5→T g 2 5 7→F g 2 3 7→False:=m1T g 2 3 5 7 l2_3 l3_5 l5_7
private lemma o78 (g:Ctx):F g 2 3 7→F g 3 5 7→T g 2 5 7→False:=m2F g 2 3 5 7 l2_3 l3_5 l5_7
private lemma o79 (g:Ctx):T g 2 3 7→T g 3 5 7→F g 2 5 7→False:=m2T g 2 3 5 7 l2_3 l3_5 l5_7
private lemma o80 (g:Ctx):F g 2 3 5→F g 3 5 7→T g 2 3 7→False:=m3F g 2 3 5 7 l2_3 l3_5 l5_7
private lemma o81 (g:Ctx):T g 2 3 8→T g 3 5 8→F g 2 5 8→False:=m2T g 2 3 5 8 l2_3 l3_5 l5_8
private lemma o82 (g:Ctx):T g 2 3 5→T g 3 5 8→F g 2 3 8→False:=m3T g 2 3 5 8 l2_3 l3_5 l5_8
private lemma o83 (g:Ctx):T g 2 3 7→T g 3 6 7→F g 2 6 7→False:=m2T g 2 3 6 7 l2_3 l3_6 l6_7
private lemma o84 (g:Ctx):T g 2 3 6→T g 3 6 7→F g 2 3 7→False:=m3T g 2 3 6 7 l2_3 l3_6 l6_7
private lemma o85 (g:Ctx):F g 2 3 9→F g 3 6 9→T g 2 6 9→False:=m2F g 2 3 6 9 l2_3 l3_6 l6_9
private lemma o86 (g:Ctx):T g 2 3 6→T g 2 6 10→F g 2 3 10→False:=m1T g 2 3 6 10 l2_3 l3_6 l6_10
private lemma o87 (g:Ctx):F g 2 3 11→F g 3 6 11→T g 2 6 11→False:=m2F g 2 3 6 11 l2_3 l3_6 l6_11
private lemma o88 (g:Ctx):T g 2 3 8→T g 3 7 8→F g 2 7 8→False:=m2T g 2 3 7 8 l2_3 l3_7 l7_8
private lemma o89 (g:Ctx):T g 2 3 7→T g 3 7 8→F g 2 3 8→False:=m3T g 2 3 7 8 l2_3 l3_7 l7_8
private lemma o90 (g:Ctx):T g 2 3 10→T g 3 8 10→F g 2 8 10→False:=m2T g 2 3 8 10 l2_3 l3_8 l8_10
private lemma o91 (g:Ctx):F g 2 4 5→F g 2 5 6→T g 2 4 6→False:=m1F g 2 4 5 6 l2_4 l4_5 l5_6
private lemma o92 (g:Ctx):F g 2 4 5→F g 2 5 7→T g 2 4 7→False:=m1F g 2 4 5 7 l2_4 l4_5 l5_7
private lemma o93 (g:Ctx):T g 2 4 7→T g 4 5 7→F g 2 5 7→False:=m2T g 2 4 5 7 l2_4 l4_5 l5_7
private lemma o94 (g:Ctx):F g 2 4 5→F g 4 5 7→T g 2 4 7→False:=m3F g 2 4 5 7 l2_4 l4_5 l5_7
private lemma o95 (g:Ctx):T g 2 4 8→T g 4 5 8→F g 2 5 8→False:=m2T g 2 4 5 8 l2_4 l4_5 l5_8
private lemma o96 (g:Ctx):F g 2 4 5→F g 4 5 9→T g 2 4 9→False:=m3F g 2 4 5 9 l2_4 l4_5 l5_9
private lemma o97 (g:Ctx):T g 2 4 10→T g 4 5 10→F g 2 5 10→False:=m2T g 2 4 5 10 l2_4 l4_5 l5_10
private lemma o98 (g:Ctx):T g 2 4 7→T g 4 6 7→F g 2 6 7→False:=m2T g 2 4 6 7 l2_4 l4_6 l6_7
private lemma o99 (g:Ctx):F g 2 4 9→F g 4 6 9→T g 2 6 9→False:=m2F g 2 4 6 9 l2_4 l4_6 l6_9
private lemma o100 (g:Ctx):F g 2 4 6→F g 4 6 9→T g 2 4 9→False:=m3F g 2 4 6 9 l2_4 l4_6 l6_9
private lemma o101 (g:Ctx):T g 2 4 6→T g 2 6 10→F g 2 4 10→False:=m1T g 2 4 6 10 l2_4 l4_6 l6_10
private lemma o102 (g:Ctx):F g 2 4 11→F g 4 6 11→T g 2 6 11→False:=m2F g 2 4 6 11 l2_4 l4_6 l6_11
private lemma o103 (g:Ctx):F g 2 4 6→F g 4 6 11→T g 2 4 11→False:=m3F g 2 4 6 11 l2_4 l4_6 l6_11
private lemma o104 (g:Ctx):T g 2 4 8→T g 4 7 8→F g 2 7 8→False:=m2T g 2 4 7 8 l2_4 l4_7 l7_8
private lemma o105 (g:Ctx):T g 2 4 7→T g 4 7 8→F g 2 4 8→False:=m3T g 2 4 7 8 l2_4 l4_7 l7_8
private lemma o106 (g:Ctx):T g 2 5 6→T g 5 6 7→F g 2 5 7→False:=m3T g 2 5 6 7 l2_5 l5_6 l6_7
private lemma o107 (g:Ctx):F g 2 5 6→F g 2 6 8→T g 2 5 8→False:=m1F g 2 5 6 8 l2_5 l5_6 l6_8
private lemma o108 (g:Ctx):F g 2 5 6→F g 2 6 11→T g 2 5 11→False:=m1F g 2 5 6 11 l2_5 l5_6 l6_11
private lemma o109 (g:Ctx):T g 2 5 8→T g 5 7 8→F g 2 7 8→False:=m2T g 2 5 7 8 l2_5 l5_7 l7_8
private lemma o110 (g:Ctx):T g 2 5 7→T g 5 7 8→F g 2 5 8→False:=m3T g 2 5 7 8 l2_5 l5_7 l7_8
private lemma o111 (g:Ctx):T g 2 5 9→T g 2 9 10→F g 2 5 10→False:=m1T g 2 5 9 10 l2_5 l5_9 l9_10
private lemma o112 (g:Ctx):T g 2 7 10→T g 7 10 11→F g 2 7 11→False:=m3T g 2 7 10 11 l2_7 l7_10 l10_11
private lemma o113 (g:Ctx):F g 2 9 10→F g 9 10 11→T g 2 9 11→False:=m3F g 2 9 10 11 l2_9 l9_10 l10_11
private lemma o114 (g:Ctx):F g 3 4 5→F g 3 5 6→T g 3 4 6→False:=m1F g 3 4 5 6 l3_4 l4_5 l5_6
private lemma o115 (g:Ctx):F g 3 4 5→F g 3 5 7→T g 3 4 7→False:=m1F g 3 4 5 7 l3_4 l4_5 l5_7
private lemma o116 (g:Ctx):T g 3 4 7→T g 4 5 7→F g 3 5 7→False:=m2T g 3 4 5 7 l3_4 l4_5 l5_7
private lemma o117 (g:Ctx):T g 3 4 8→T g 4 5 8→F g 3 5 8→False:=m2T g 3 4 5 8 l3_4 l4_5 l5_8
private lemma o118 (g:Ctx):F g 3 4 5→F g 4 5 9→T g 3 4 9→False:=m3F g 3 4 5 9 l3_4 l4_5 l5_9
private lemma o119 (g:Ctx):F g 3 4 6→F g 3 6 9→T g 3 4 9→False:=m1F g 3 4 6 9 l3_4 l4_6 l6_9
private lemma o120 (g:Ctx):T g 3 4 6→T g 3 6 9→F g 3 4 9→False:=m1T g 3 4 6 9 l3_4 l4_6 l6_9
private lemma o121 (g:Ctx):F g 3 4 9→F g 4 6 9→T g 3 6 9→False:=m2F g 3 4 6 9 l3_4 l4_6 l6_9
private lemma o122 (g:Ctx):T g 3 4 9→T g 4 6 9→F g 3 6 9→False:=m2T g 3 4 6 9 l3_4 l4_6 l6_9
private lemma o123 (g:Ctx):F g 3 4 6→F g 4 6 9→T g 3 4 9→False:=m3F g 3 4 6 9 l3_4 l4_6 l6_9
private lemma o124 (g:Ctx):T g 3 4 6→T g 4 6 9→F g 3 4 9→False:=m3T g 3 4 6 9 l3_4 l4_6 l6_9
private lemma o125 (g:Ctx):F g 3 4 6→F g 3 6 10→T g 3 4 10→False:=m1F g 3 4 6 10 l3_4 l4_6 l6_10
private lemma o126 (g:Ctx):F g 3 4 10→F g 4 6 10→T g 3 6 10→False:=m2F g 3 4 6 10 l3_4 l4_6 l6_10
private lemma o127 (g:Ctx):F g 3 4 6→F g 4 6 10→T g 3 4 10→False:=m3F g 3 4 6 10 l3_4 l4_6 l6_10
private lemma o128 (g:Ctx):F g 3 4 11→F g 4 6 11→T g 3 6 11→False:=m2F g 3 4 6 11 l3_4 l4_6 l6_11
private lemma o129 (g:Ctx):F g 3 4 6→F g 4 6 11→T g 3 4 11→False:=m3F g 3 4 6 11 l3_4 l4_6 l6_11
private lemma o130 (g:Ctx):F g 3 4 11→F g 4 9 11→T g 3 9 11→False:=m2F g 3 4 9 11 l3_4 l4_9 l9_11
private lemma o131 (g:Ctx):T g 3 5 6→T g 5 6 7→F g 3 5 7→False:=m3T g 3 5 6 7 l3_5 l5_6 l6_7
private lemma o132 (g:Ctx):T g 3 5 9→T g 5 6 9→F g 3 6 9→False:=m2T g 3 5 6 9 l3_5 l5_6 l6_9
private lemma o133 (g:Ctx):T g 3 5 6→T g 5 6 9→F g 3 5 9→False:=m3T g 3 5 6 9 l3_5 l5_6 l6_9
private lemma o134 (g:Ctx):F g 3 5 7→F g 3 7 8→T g 3 5 8→False:=m1F g 3 5 7 8 l3_5 l5_7 l7_8
private lemma o135 (g:Ctx):T g 3 5 8→T g 5 7 8→F g 3 7 8→False:=m2T g 3 5 7 8 l3_5 l5_7 l7_8
private lemma o136 (g:Ctx):T g 3 5 7→T g 5 7 8→F g 3 5 8→False:=m3T g 3 5 7 8 l3_5 l5_7 l7_8
private lemma o137 (g:Ctx):T g 3 5 9→T g 3 9 10→F g 3 5 10→False:=m1T g 3 5 9 10 l3_5 l5_9 l9_10
private lemma o138 (g:Ctx):T g 3 5 11→T g 5 10 11→F g 3 10 11→False:=m2T g 3 5 10 11 l3_5 l5_10 l10_11
private lemma o139 (g:Ctx):T g 3 5 10→T g 5 10 11→F g 3 5 11→False:=m3T g 3 5 10 11 l3_5 l5_10 l10_11
private lemma o140 (g:Ctx):F g 3 6 10→F g 6 9 10→T g 3 9 10→False:=m2F g 3 6 9 10 l3_6 l6_9 l9_10
private lemma o141 (g:Ctx):F g 3 6 9→F g 6 9 10→T g 3 6 10→False:=m3F g 3 6 9 10 l3_6 l6_9 l9_10
private lemma o142 (g:Ctx):T g 3 6 11→T g 6 9 11→F g 3 9 11→False:=m2T g 3 6 9 11 l3_6 l6_9 l9_11
private lemma o143 (g:Ctx):T g 3 6 12→T g 6 9 12→F g 3 9 12→False:=m2T g 3 6 9 12 l3_6 l6_9 l9_12
private lemma o144 (g:Ctx):T g 3 6 9→T g 6 9 12→F g 3 6 12→False:=m3T g 3 6 9 12 l3_6 l6_9 l9_12
private lemma o145 (g:Ctx):F g 3 6 15→F g 6 9 15→T g 3 9 15→False:=m2F g 3 6 9 15 l3_6 l6_9 l9_15
private lemma o146 (g:Ctx):F g 3 6 9→F g 6 9 15→T g 3 6 15→False:=m3F g 3 6 9 15 l3_6 l6_9 l9_15
private lemma o147 (g:Ctx):F g 3 6 10→F g 6 10 11→T g 3 6 11→False:=m3F g 3 6 10 11 l3_6 l6_10 l10_11
private lemma o148 (g:Ctx):T g 3 7 10→T g 3 10 11→F g 3 7 11→False:=m1T g 3 7 10 11 l3_7 l7_10 l10_11
private lemma o149 (g:Ctx):T g 3 8 9→T g 3 9 11→F g 3 8 11→False:=m1T g 3 8 9 11 l3_8 l8_9 l9_11
private lemma o150 (g:Ctx):T g 3 8 9→T g 8 9 11→F g 3 8 11→False:=m3T g 3 8 9 11 l3_8 l8_9 l9_11
private lemma o151 (g:Ctx):T g 3 8 10→T g 8 10 11→F g 3 8 11→False:=m3T g 3 8 10 11 l3_8 l8_10 l10_11
private lemma o152 (g:Ctx):F g 3 9 10→F g 9 10 11→T g 3 9 11→False:=m3F g 3 9 10 11 l3_9 l9_10 l10_11
private lemma o153 (g:Ctx):F g 3 9 10→F g 9 10 14→T g 3 9 14→False:=m3F g 3 9 10 14 l3_9 l9_10 l10_14
private lemma o154 (g:Ctx):F g 3 9 11→F g 9 11 12→T g 3 9 12→False:=m3F g 3 9 11 12 l3_9 l9_11 l11_12
private lemma o155 (g:Ctx):F g 3 9 13→F g 9 12 13→T g 3 12 13→False:=m2F g 3 9 12 13 l3_9 l9_12 l12_13
private lemma o156 (g:Ctx):F g 3 9 12→F g 9 12 13→T g 3 9 13→False:=m3F g 3 9 12 13 l3_9 l9_12 l12_13
private lemma o157 (g:Ctx):T g 4 5 9→T g 5 6 9→F g 4 6 9→False:=m2T g 4 5 6 9 l4_5 l5_6 l6_9
private lemma o158 (g:Ctx):F g 4 5 6→F g 4 6 10→T g 4 5 10→False:=m1F g 4 5 6 10 l4_5 l5_6 l6_10
private lemma o159 (g:Ctx):T g 4 5 11→T g 5 6 11→F g 4 6 11→False:=m2T g 4 5 6 11 l4_5 l5_6 l6_11
private lemma o160 (g:Ctx):T g 4 5 7→T g 4 7 8→F g 4 5 8→False:=m1T g 4 5 7 8 l4_5 l5_7 l7_8
private lemma o161 (g:Ctx):T g 4 5 8→T g 5 7 8→F g 4 7 8→False:=m2T g 4 5 7 8 l4_5 l5_7 l7_8
private lemma o162 (g:Ctx):F g 4 5 7→F g 4 7 10→T g 4 5 10→False:=m1F g 4 5 7 10 l4_5 l5_7 l7_10
private lemma o163 (g:Ctx):T g 4 5 10→T g 5 7 10→F g 4 7 10→False:=m2T g 4 5 7 10 l4_5 l5_7 l7_10
private lemma o164 (g:Ctx):F g 4 5 7→F g 4 7 11→T g 4 5 11→False:=m1F g 4 5 7 11 l4_5 l5_7 l7_11
private lemma o165 (g:Ctx):F g 4 5 10→F g 5 9 10→T g 4 9 10→False:=m2F g 4 5 9 10 l4_5 l5_9 l9_10
private lemma o166 (g:Ctx):F g 4 6 8→F g 6 7 8→T g 4 7 8→False:=m2F g 4 6 7 8 l4_6 l6_7 l7_8
private lemma o167 (g:Ctx):T g 4 6 10→T g 6 7 10→F g 4 7 10→False:=m2T g 4 6 7 10 l4_6 l6_7 l7_10
private lemma o168 (g:Ctx):F g 4 6 7→F g 4 7 11→T g 4 6 11→False:=m1F g 4 6 7 11 l4_6 l6_7 l7_11
private lemma o169 (g:Ctx):T g 4 6 12→T g 6 7 12→F g 4 7 12→False:=m2T g 4 6 7 12 l4_6 l6_7 l7_12
private lemma o170 (g:Ctx):F g 4 6 11→F g 6 8 11→T g 4 8 11→False:=m2F g 4 6 8 11 l4_6 l6_8 l8_11
private lemma o171 (g:Ctx):T g 4 6 8→T g 6 8 12→F g 4 6 12→False:=m3T g 4 6 8 12 l4_6 l6_8 l8_12
private lemma o172 (g:Ctx):F g 4 6 10→F g 6 9 10→T g 4 9 10→False:=m2F g 4 6 9 10 l4_6 l6_9 l9_10
private lemma o173 (g:Ctx):F g 4 6 9→F g 6 9 10→T g 4 6 10→False:=m3F g 4 6 9 10 l4_6 l6_9 l9_10
private lemma o174 (g:Ctx):T g 4 6 11→T g 6 9 11→F g 4 9 11→False:=m2T g 4 6 9 11 l4_6 l6_9 l9_11
private lemma o175 (g:Ctx):T g 4 6 9→T g 6 9 11→F g 4 6 11→False:=m3T g 4 6 9 11 l4_6 l6_9 l9_11
private lemma o176 (g:Ctx):T g 4 6 12→T g 6 9 12→F g 4 9 12→False:=m2T g 4 6 9 12 l4_6 l6_9 l9_12
private lemma o177 (g:Ctx):T g 4 6 9→T g 6 9 12→F g 4 6 12→False:=m3T g 4 6 9 12 l4_6 l6_9 l9_12
private lemma o178 (g:Ctx):F g 4 6 14→F g 6 9 14→T g 4 9 14→False:=m2F g 4 6 9 14 l4_6 l6_9 l9_14
private lemma o179 (g:Ctx):F g 4 6 9→F g 6 9 14→T g 4 6 14→False:=m3F g 4 6 9 14 l4_6 l6_9 l9_14
private lemma o180 (g:Ctx):F g 4 6 15→F g 6 9 15→T g 4 9 15→False:=m2F g 4 6 9 15 l4_6 l6_9 l9_15
private lemma o181 (g:Ctx):F g 4 6 9→F g 6 9 15→T g 4 6 15→False:=m3F g 4 6 9 15 l4_6 l6_9 l9_15
private lemma o182 (g:Ctx):F g 4 6 11→F g 6 10 11→T g 4 10 11→False:=m2F g 4 6 10 11 l4_6 l6_10 l10_11
private lemma o183 (g:Ctx):F g 4 6 10→F g 6 10 11→T g 4 6 11→False:=m3F g 4 6 10 11 l4_6 l6_10 l10_11
private lemma o184 (g:Ctx):F g 4 6 14→F g 6 10 14→T g 4 10 14→False:=m2F g 4 6 10 14 l4_6 l6_10 l10_14
private lemma o185 (g:Ctx):F g 4 7 8→F g 4 8 11→T g 4 7 11→False:=m1F g 4 7 8 11 l4_7 l7_8 l8_11
private lemma o186 (g:Ctx):F g 4 7 11→F g 7 8 11→T g 4 8 11→False:=m2F g 4 7 8 11 l4_7 l7_8 l8_11
private lemma o187 (g:Ctx):F g 4 7 8→F g 7 8 11→T g 4 7 11→False:=m3F g 4 7 8 11 l4_7 l7_8 l8_11
private lemma o188 (g:Ctx):F g 4 7 8→F g 4 8 12→T g 4 7 12→False:=m1F g 4 7 8 12 l4_7 l7_8 l8_12
private lemma o189 (g:Ctx):T g 4 7 9→T g 4 9 10→F g 4 7 10→False:=m1T g 4 7 9 10 l4_7 l7_9 l9_10
private lemma o190 (g:Ctx):F g 4 7 10→F g 7 9 10→T g 4 9 10→False:=m2F g 4 7 9 10 l4_7 l7_9 l9_10
private lemma o191 (g:Ctx):F g 4 7 12→F g 7 11 12→T g 4 11 12→False:=m2F g 4 7 11 12 l4_7 l7_11 l11_12
private lemma o192 (g:Ctx):F g 4 7 11→F g 7 11 12→T g 4 7 12→False:=m3F g 4 7 11 12 l4_7 l7_11 l11_12
private lemma o193 (g:Ctx):T g 4 8 10→T g 8 10 11→F g 4 8 11→False:=m3T g 4 8 10 11 l4_8 l8_10 l10_11
private lemma o194 (g:Ctx):T g 4 8 11→T g 8 11 12→F g 4 8 12→False:=m3T g 4 8 11 12 l4_8 l8_11 l11_12
private lemma o195 (g:Ctx):F g 4 9 10→F g 4 10 11→T g 4 9 11→False:=m1F g 4 9 10 11 l4_9 l9_10 l10_11
private lemma o196 (g:Ctx):F g 4 9 10→F g 9 10 11→T g 4 9 11→False:=m3F g 4 9 10 11 l4_9 l9_10 l10_11
private lemma o197 (g:Ctx):F g 4 9 11→F g 9 11 12→T g 4 9 12→False:=m3F g 4 9 11 12 l4_9 l9_11 l11_12
private lemma o198 (g:Ctx):F g 4 9 11→F g 9 11 13→T g 4 9 13→False:=m3F g 4 9 11 13 l4_9 l9_11 l11_13
private lemma o199 (g:Ctx):F g 4 9 13→F g 9 12 13→T g 4 12 13→False:=m2F g 4 9 12 13 l4_9 l9_12 l12_13
private lemma o200 (g:Ctx):F g 4 9 12→F g 9 12 13→T g 4 9 13→False:=m3F g 4 9 12 13 l4_9 l9_12 l12_13
private lemma o201 (g:Ctx):T g 5 6 7→T g 5 7 8→F g 5 6 8→False:=m1T g 5 6 7 8 l5_6 l6_7 l7_8
private lemma o202 (g:Ctx):T g 5 6 7→T g 5 7 10→F g 5 6 10→False:=m1T g 5 6 7 10 l5_6 l6_7 l7_10
private lemma o203 (g:Ctx):F g 5 6 10→F g 6 7 10→T g 5 7 10→False:=m2F g 5 6 7 10 l5_6 l6_7 l7_10
private lemma o204 (g:Ctx):T g 5 6 7→T g 5 7 11→F g 5 6 11→False:=m1T g 5 6 7 11 l5_6 l6_7 l7_11
private lemma o205 (g:Ctx):T g 5 6 10→T g 6 8 10→F g 5 8 10→False:=m2T g 5 6 8 10 l5_6 l6_8 l8_10
private lemma o206 (g:Ctx):T g 5 6 9→T g 5 9 10→F g 5 6 10→False:=m1T g 5 6 9 10 l5_6 l6_9 l9_10
private lemma o207 (g:Ctx):T g 5 6 9→T g 6 9 10→F g 5 6 10→False:=m3T g 5 6 9 10 l5_6 l6_9 l9_10
private lemma o208 (g:Ctx):T g 5 6 9→T g 6 9 11→F g 5 6 11→False:=m3T g 5 6 9 11 l5_6 l6_9 l9_11
private lemma o209 (g:Ctx):T g 5 6 9→T g 6 9 12→F g 5 6 12→False:=m3T g 5 6 9 12 l5_6 l6_9 l9_12
private lemma o210 (g:Ctx):T g 5 6 14→T g 6 9 14→F g 5 9 14→False:=m2T g 5 6 9 14 l5_6 l6_9 l9_14
private lemma o211 (g:Ctx):T g 5 6 9→T g 6 9 14→F g 5 6 14→False:=m3T g 5 6 9 14 l5_6 l6_9 l9_14
private lemma o212 (g:Ctx):T g 5 6 11→T g 6 10 11→F g 5 10 11→False:=m2T g 5 6 10 11 l5_6 l6_10 l10_11
private lemma o213 (g:Ctx):T g 5 6 12→T g 5 12 13→F g 5 6 13→False:=m1T g 5 6 12 13 l5_6 l6_12 l12_13
private lemma o214 (g:Ctx):T g 5 7 8→T g 5 8 10→F g 5 7 10→False:=m1T g 5 7 8 10 l5_7 l7_8 l8_10
private lemma o215 (g:Ctx):T g 5 7 10→T g 7 8 10→F g 5 8 10→False:=m2T g 5 7 8 10 l5_7 l7_8 l8_10
private lemma o216 (g:Ctx):T g 5 7 8→T g 7 8 10→F g 5 7 10→False:=m3T g 5 7 8 10 l5_7 l7_8 l8_10
private lemma o217 (g:Ctx):F g 5 7 11→F g 7 8 11→T g 5 8 11→False:=m2F g 5 7 8 11 l5_7 l7_8 l8_11
private lemma o218 (g:Ctx):F g 5 7 8→F g 7 8 11→T g 5 7 11→False:=m3F g 5 7 8 11 l5_7 l7_8 l8_11
private lemma o219 (g:Ctx):T g 5 7 8→T g 7 8 12→F g 5 7 12→False:=m3T g 5 7 8 12 l5_7 l7_8 l8_12
private lemma o220 (g:Ctx):T g 5 7 8→T g 5 8 13→F g 5 7 13→False:=m1T g 5 7 8 13 l5_7 l7_8 l8_13
private lemma o221 (g:Ctx):T g 5 7 9→T g 5 9 10→F g 5 7 10→False:=m1T g 5 7 9 10 l5_7 l7_9 l9_10
private lemma o222 (g:Ctx):T g 5 7 9→T g 5 9 11→F g 5 7 11→False:=m1T g 5 7 9 11 l5_7 l7_9 l9_11
private lemma o223 (g:Ctx):T g 5 7 9→T g 7 9 11→F g 5 7 11→False:=m3T g 5 7 9 11 l5_7 l7_9 l9_11
private lemma o224 (g:Ctx):F g 5 7 10→F g 5 10 11→T g 5 7 11→False:=m1F g 5 7 10 11 l5_7 l7_10 l10_11
private lemma o225 (g:Ctx):T g 5 7 10→T g 5 10 11→F g 5 7 11→False:=m1T g 5 7 10 11 l5_7 l7_10 l10_11
private lemma o226 (g:Ctx):F g 5 7 11→F g 7 10 11→T g 5 10 11→False:=m2F g 5 7 10 11 l5_7 l7_10 l10_11
private lemma o227 (g:Ctx):T g 5 7 10→T g 7 10 12→F g 5 7 12→False:=m3T g 5 7 10 12 l5_7 l7_10 l10_12
private lemma o228 (g:Ctx):T g 5 7 11→T g 5 11 13→F g 5 7 13→False:=m1T g 5 7 11 13 l5_7 l7_11 l11_13
private lemma o229 (g:Ctx):T g 5 7 13→T g 7 11 13→F g 5 11 13→False:=m2T g 5 7 11 13 l5_7 l7_11 l11_13
private lemma o230 (g:Ctx):T g 5 7 11→T g 7 11 13→F g 5 7 13→False:=m3T g 5 7 11 13 l5_7 l7_11 l11_13
private lemma o231 (g:Ctx):T g 5 8 9→T g 5 9 11→F g 5 8 11→False:=m1T g 5 8 9 11 l5_8 l8_9 l9_11
private lemma o232 (g:Ctx):T g 5 8 9→T g 8 9 11→F g 5 8 11→False:=m3T g 5 8 9 11 l5_8 l8_9 l9_11
private lemma o233 (g:Ctx):T g 5 8 10→T g 5 10 11→F g 5 8 11→False:=m1T g 5 8 10 11 l5_8 l8_10 l10_11
private lemma o234 (g:Ctx):T g 5 8 10→T g 8 10 11→F g 5 8 11→False:=m3T g 5 8 10 11 l5_8 l8_10 l10_11
private lemma o235 (g:Ctx):T g 5 8 11→T g 8 11 12→F g 5 8 12→False:=m3T g 5 8 11 12 l5_8 l8_11 l11_12
private lemma o236 (g:Ctx):T g 5 8 12→T g 5 12 13→F g 5 8 13→False:=m1T g 5 8 12 13 l5_8 l8_12 l12_13
private lemma o237 (g:Ctx):F g 5 9 10→F g 9 10 14→T g 5 9 14→False:=m3F g 5 9 10 14 l5_9 l9_10 l10_14
private lemma o238 (g:Ctx):T g 5 10 11→T g 5 11 13→F g 5 10 13→False:=m1T g 5 10 11 13 l5_10 l10_11 l11_13
private lemma o239 (g:Ctx):T g 5 10 11→T g 10 11 13→F g 5 10 13→False:=m3T g 5 10 11 13 l5_10 l10_11 l11_13
private lemma o240 (g:Ctx):T g 5 10 12→T g 5 12 13→F g 5 10 13→False:=m1T g 5 10 12 13 l5_10 l10_12 l12_13
private lemma o241 (g:Ctx):T g 5 10 12→T g 10 12 13→F g 5 10 13→False:=m3T g 5 10 12 13 l5_10 l10_12 l12_13
private lemma o242 (g:Ctx):F g 5 11 13→F g 11 12 13→T g 5 12 13→False:=m2F g 5 11 12 13 l5_11 l11_12 l12_13
private lemma o243 (g:Ctx):F g 6 7 8→F g 7 8 9→T g 6 7 9→False:=m3F g 6 7 8 9 l6_7 l7_8 l8_9
private lemma o244 (g:Ctx):F g 6 7 8→F g 6 8 10→T g 6 7 10→False:=m1F g 6 7 8 10 l6_7 l7_8 l8_10
private lemma o245 (g:Ctx):F g 6 7 8→F g 7 8 10→T g 6 7 10→False:=m3F g 6 7 8 10 l6_7 l7_8 l8_10
private lemma o246 (g:Ctx):F g 6 7 11→F g 7 8 11→T g 6 8 11→False:=m2F g 6 7 8 11 l6_7 l7_8 l8_11
private lemma o247 (g:Ctx):F g 6 7 8→F g 7 8 11→T g 6 7 11→False:=m3F g 6 7 8 11 l6_7 l7_8 l8_11
private lemma o248 (g:Ctx):F g 6 7 8→F g 7 8 12→T g 6 7 12→False:=m3F g 6 7 8 12 l6_7 l7_8 l8_12
private lemma o249 (g:Ctx):F g 6 7 8→F g 7 8 13→T g 6 7 13→False:=m3F g 6 7 8 13 l6_7 l7_8 l8_13
private lemma o250 (g:Ctx):F g 6 7 9→F g 6 9 10→T g 6 7 10→False:=m1F g 6 7 9 10 l6_7 l7_9 l9_10
private lemma o251 (g:Ctx):F g 6 7 11→F g 7 9 11→T g 6 9 11→False:=m2F g 6 7 9 11 l6_7 l7_9 l9_11
private lemma o252 (g:Ctx):F g 6 7 12→F g 7 9 12→T g 6 9 12→False:=m2F g 6 7 9 12 l6_7 l7_9 l9_12
private lemma o253 (g:Ctx):F g 6 7 11→F g 7 10 11→T g 6 10 11→False:=m2F g 6 7 10 11 l6_7 l7_10 l10_11
private lemma o254 (g:Ctx):F g 6 7 11→F g 6 11 12→T g 6 7 12→False:=m1F g 6 7 11 12 l6_7 l7_11 l11_12
private lemma o255 (g:Ctx):F g 6 9 10→F g 6 10 11→T g 6 9 11→False:=m1F g 6 9 10 11 l6_9 l9_10 l10_11
private lemma o256 (g:Ctx):F g 6 9 10→F g 9 10 11→T g 6 9 11→False:=m3F g 6 9 10 11 l6_9 l9_10 l10_11
private lemma o257 (g:Ctx):F g 6 9 10→F g 6 10 12→T g 6 9 12→False:=m1F g 6 9 10 12 l6_9 l9_10 l10_12
private lemma o258 (g:Ctx):T g 6 9 12→T g 9 10 12→F g 6 10 12→False:=m2T g 6 9 10 12 l6_9 l9_10 l10_12
private lemma o259 (g:Ctx):F g 6 9 10→F g 9 10 12→T g 6 9 12→False:=m3F g 6 9 10 12 l6_9 l9_10 l10_12
private lemma o260 (g:Ctx):F g 6 9 10→F g 9 10 14→T g 6 9 14→False:=m3F g 6 9 10 14 l6_9 l9_10 l10_14
private lemma o261 (g:Ctx):T g 6 9 11→T g 6 11 14→F g 6 9 14→False:=m1T g 6 9 11 14 l6_9 l9_11 l11_14
private lemma o262 (g:Ctx):F g 6 9 13→F g 9 13 14→T g 6 9 14→False:=m3F g 6 9 13 14 l6_9 l9_13 l13_14
private lemma o263 (g:Ctx):F g 6 10 11→F g 6 11 12→T g 6 10 12→False:=m1F g 6 10 11 12 l6_10 l10_11 l11_12
private lemma o264 (g:Ctx):T g 7 8 10→T g 7 10 11→F g 7 8 11→False:=m1T g 7 8 10 11 l7_8 l8_10 l10_11
private lemma o265 (g:Ctx):F g 7 8 11→F g 8 10 11→T g 7 10 11→False:=m2F g 7 8 10 11 l7_8 l8_10 l10_11
private lemma o266 (g:Ctx):T g 7 8 10→T g 8 10 11→F g 7 8 11→False:=m3T g 7 8 10 11 l7_8 l8_10 l10_11
private lemma o267 (g:Ctx):F g 7 8 11→F g 7 11 12→T g 7 8 12→False:=m1F g 7 8 11 12 l7_8 l8_11 l11_12
private lemma o268 (g:Ctx):T g 7 8 12→T g 7 12 13→F g 7 8 13→False:=m1T g 7 8 12 13 l7_8 l8_12 l12_13
private lemma o269 (g:Ctx):T g 7 10 11→T g 7 11 12→F g 7 10 12→False:=m1T g 7 10 11 12 l7_10 l10_11 l11_12
private lemma o270 (g:Ctx):F g 7 10 12→F g 10 11 12→T g 7 11 12→False:=m2F g 7 10 11 12 l7_10 l10_11 l11_12
private lemma o271 (g:Ctx):F g 7 10 13→F g 10 11 13→T g 7 11 13→False:=m2F g 7 10 11 13 l7_10 l10_11 l11_13
private lemma o272 (g:Ctx):T g 7 10 13→T g 10 11 13→F g 7 11 13→False:=m2T g 7 10 11 13 l7_10 l10_11 l11_13
private lemma o273 (g:Ctx):T g 7 10 11→T g 10 11 13→F g 7 10 13→False:=m3T g 7 10 11 13 l7_10 l10_11 l11_13
private lemma o274 (g:Ctx):T g 7 11 13→T g 11 12 13→F g 7 12 13→False:=m2T g 7 11 12 13 l7_11 l11_12 l12_13
private lemma o275 (g:Ctx):T g 7 11 12→T g 11 12 13→F g 7 11 13→False:=m3T g 7 11 12 13 l7_11 l11_12 l12_13
private lemma o276 (g:Ctx):F g 8 10 12→F g 10 11 12→T g 8 11 12→False:=m2F g 8 10 11 12 l8_10 l10_11 l11_12
private lemma o277 (g:Ctx):T g 8 10 11→T g 8 11 13→F g 8 10 13→False:=m1T g 8 10 11 13 l8_10 l10_11 l11_13
private lemma o278 (g:Ctx):T g 8 10 12→T g 8 12 13→F g 8 10 13→False:=m1T g 8 10 12 13 l8_10 l10_12 l12_13
private lemma o279 (g:Ctx):T g 8 10 12→T g 10 12 13→F g 8 10 13→False:=m3T g 8 10 12 13 l8_10 l10_12 l12_13
private lemma o280 (g:Ctx):T g 8 11 13→T g 11 12 13→F g 8 12 13→False:=m2T g 8 11 12 13 l8_11 l11_12 l12_13
private lemma o281 (g:Ctx):F g 9 11 15→F g 11 14 15→T g 9 14 15→False:=m2F g 9 11 14 15 l9_11 l11_14 l14_15
private lemma o282 (g:Ctx):F g 9 12 15→F g 12 14 15→T g 9 14 15→False:=m2F g 9 12 14 15 l9_12 l12_14 l14_15
private lemma o283 (g:Ctx):T g 10 11 13→T g 11 12 13→F g 10 12 13→False:=m2T g 10 11 12 13 l10_11 l11_12 l12_13
private lemma o284 (g:Ctx):T g 10 11 12→T g 11 12 13→F g 10 11 13→False:=m3T g 10 11 12 13 l10_11 l11_12 l12_13
private lemma o285 (g:Ctx):F g 10 11 14→F g 11 13 14→T g 10 13 14→False:=m2F g 10 11 13 14 l10_11 l11_13 l13_14
private lemma o286 (g:Ctx):F g 10 11 13→F g 11 13 14→T g 10 11 14→False:=m3F g 10 11 13 14 l10_11 l11_13 l13_14
private lemma o287 (g:Ctx):F g 10 12 14→F g 12 13 14→T g 10 13 14→False:=m2F g 10 12 13 14 l10_12 l12_13 l13_14
private lemma o288 (g:Ctx):F g 10 12 13→F g 12 13 14→T g 10 12 14→False:=m3F g 10 12 13 14 l10_12 l12_13 l13_14
private lemma o289 (g:Ctx):F g 12 13 15→F g 13 14 15→T g 12 14 15→False:=m2F g 12 13 14 15 l12_13 l13_14 l14_15
private lemma o290 (g:Ctx):F g 12 13 14→F g 13 14 15→T g 12 13 15→False:=m3F g 12 13 14 15 l12_13 l13_14 l14_15
private lemma o291 (g:Ctx):T g 0 1 2→T g 1 2 4→T g 2 4 5→False:=k5 g 0 1 2 4 5 l0_1 l1_2 l2_4 l4_5
private lemma o292 (g:Ctx):T g 0 1 2→T g 1 2 4→T g 2 4 7→False:=k5 g 0 1 2 4 7 l0_1 l1_2 l2_4 l4_7
private lemma o293 (g:Ctx):T g 0 1 2→T g 1 2 4→T g 2 4 8→False:=k5 g 0 1 2 4 8 l0_1 l1_2 l2_4 l4_8
private lemma o294 (g:Ctx):T g 0 1 2→T g 1 2 5→T g 2 5 7→False:=k5 g 0 1 2 5 7 l0_1 l1_2 l2_5 l5_7
private lemma o295 (g:Ctx):T g 0 1 2→T g 1 2 5→T g 2 5 8→False:=k5 g 0 1 2 5 8 l0_1 l1_2 l2_5 l5_8
private lemma o296 (g:Ctx):T g 0 1 2→T g 1 2 5→T g 2 5 10→False:=k5 g 0 1 2 5 10 l0_1 l1_2 l2_5 l5_10
private lemma o297 (g:Ctx):T g 0 1 2→T g 1 2 6→T g 2 6 7→False:=k5 g 0 1 2 6 7 l0_1 l1_2 l2_6 l6_7
private lemma o298 (g:Ctx):T g 0 1 2→T g 1 2 7→T g 2 7 8→False:=k5 g 0 1 2 7 8 l0_1 l1_2 l2_7 l7_8
private lemma o299 (g:Ctx):T g 0 1 2→T g 1 2 8→T g 2 8 10→False:=k5 g 0 1 2 8 10 l0_1 l1_2 l2_8 l8_10
private lemma o300 (g:Ctx):T g 0 1 3→T g 1 3 4→T g 3 4 5→False:=k5 g 0 1 3 4 5 l0_1 l1_3 l3_4 l4_5
private lemma o301 (g:Ctx):T g 0 1 3→T g 1 3 4→T g 3 4 7→False:=k5 g 0 1 3 4 7 l0_1 l1_3 l3_4 l4_7
private lemma o302 (g:Ctx):T g 0 1 3→T g 1 3 5→T g 3 5 7→False:=k5 g 0 1 3 5 7 l0_1 l1_3 l3_5 l5_7
private lemma o303 (g:Ctx):T g 0 1 3→T g 1 3 5→T g 3 5 8→False:=k5 g 0 1 3 5 8 l0_1 l1_3 l3_5 l5_8
private lemma o304 (g:Ctx):T g 0 1 3→T g 1 3 5→T g 3 5 10→False:=k5 g 0 1 3 5 10 l0_1 l1_3 l3_5 l5_10
private lemma o305 (g:Ctx):T g 0 1 3→T g 1 3 6→T g 3 6 7→False:=k5 g 0 1 3 6 7 l0_1 l1_3 l3_6 l6_7
private lemma o306 (g:Ctx):T g 0 1 3→T g 1 3 7→T g 3 7 8→False:=k5 g 0 1 3 7 8 l0_1 l1_3 l3_7 l7_8
private lemma o307 (g:Ctx):T g 0 1 4→T g 1 4 5→T g 4 5 8→False:=k5 g 0 1 4 5 8 l0_1 l1_4 l4_5 l5_8
private lemma o308 (g:Ctx):T g 0 1 4→T g 1 4 6→T g 4 6 7→False:=k5 g 0 1 4 6 7 l0_1 l1_4 l4_6 l6_7
private lemma o309 (g:Ctx):T g 0 1 4→T g 1 4 9→T g 4 9 11→False:=k5 g 0 1 4 9 11 l0_1 l1_4 l4_9 l9_11
private lemma o310 (g:Ctx):T g 0 1 5→T g 1 5 7→T g 5 7 8→False:=k5 g 0 1 5 7 8 l0_1 l1_5 l5_7 l7_8
private lemma o311 (g:Ctx):T g 0 1 5→T g 1 5 8→T g 5 8 10→False:=k5 g 0 1 5 8 10 l0_1 l1_5 l5_8 l8_10
private lemma o312 (g:Ctx):T g 0 1 5→T g 1 5 8→T g 5 8 13→False:=k5 g 0 1 5 8 13 l0_1 l1_5 l5_8 l8_13
private lemma o313 (g:Ctx):T g 0 2 3→T g 2 3 4→T g 3 4 5→False:=k5 g 0 2 3 4 5 l0_2 l2_3 l3_4 l4_5
private lemma o314 (g:Ctx):T g 0 2 3→T g 2 3 4→T g 3 4 7→False:=k5 g 0 2 3 4 7 l0_2 l2_3 l3_4 l4_7
private lemma o315 (g:Ctx):T g 0 2 3→T g 2 3 5→T g 3 5 7→False:=k5 g 0 2 3 5 7 l0_2 l2_3 l3_5 l5_7
private lemma o316 (g:Ctx):T g 0 2 3→T g 2 3 5→T g 3 5 8→False:=k5 g 0 2 3 5 8 l0_2 l2_3 l3_5 l5_8
private lemma o317 (g:Ctx):T g 0 2 3→T g 2 3 5→T g 3 5 10→False:=k5 g 0 2 3 5 10 l0_2 l2_3 l3_5 l5_10
private lemma o318 (g:Ctx):T g 0 2 3→T g 2 3 6→T g 3 6 7→False:=k5 g 0 2 3 6 7 l0_2 l2_3 l3_6 l6_7
private lemma o319 (g:Ctx):T g 0 2 3→T g 2 3 6→T g 3 6 11→False:=k5 g 0 2 3 6 11 l0_2 l2_3 l3_6 l6_11
private lemma o320 (g:Ctx):T g 0 2 3→T g 2 3 7→T g 3 7 8→False:=k5 g 0 2 3 7 8 l0_2 l2_3 l3_7 l7_8
private lemma o321 (g:Ctx):T g 0 2 4→T g 2 4 6→T g 4 6 7→False:=k5 g 0 2 4 6 7 l0_2 l2_4 l4_6 l6_7
private lemma o322 (g:Ctx):T g 0 2 4→T g 2 4 7→T g 4 7 8→False:=k5 g 0 2 4 7 8 l0_2 l2_4 l4_7 l7_8
private lemma o323 (g:Ctx):T g 0 2 4→T g 2 4 7→T g 4 7 10→False:=k5 g 0 2 4 7 10 l0_2 l2_4 l4_7 l7_10
private lemma o324 (g:Ctx):T g 0 2 5→T g 2 5 7→T g 5 7 8→False:=k5 g 0 2 5 7 8 l0_2 l2_5 l5_7 l7_8
private lemma o325 (g:Ctx):T g 0 2 5→T g 2 5 7→T g 5 7 11→False:=k5 g 0 2 5 7 11 l0_2 l2_5 l5_7 l7_11
private lemma o326 (g:Ctx):T g 0 2 5→T g 2 5 8→T g 5 8 10→False:=k5 g 0 2 5 8 10 l0_2 l2_5 l5_8 l8_10
private lemma o327 (g:Ctx):T g 0 2 5→T g 2 5 8→T g 5 8 13→False:=k5 g 0 2 5 8 13 l0_2 l2_5 l5_8 l8_13
private lemma o328 (g:Ctx):T g 0 2 6→T g 2 6 10→T g 6 10 13→False:=k5 g 0 2 6 10 13 l0_2 l2_6 l6_10 l10_13
private lemma o329 (g:Ctx):T g 0 2 7→T g 2 7 8→T g 7 8 13→False:=k5 g 0 2 7 8 13 l0_2 l2_7 l7_8 l8_13
private lemma o330 (g:Ctx):T g 0 2 7→T g 2 7 11→T g 7 11 13→False:=k5 g 0 2 7 11 13 l0_2 l2_7 l7_11 l11_13
private lemma o331 (g:Ctx):T g 0 3 4→T g 3 4 5→T g 4 5 8→False:=k5 g 0 3 4 5 8 l0_3 l3_4 l4_5 l5_8
private lemma o332 (g:Ctx):T g 0 3 4→T g 3 4 6→T g 4 6 7→False:=k5 g 0 3 4 6 7 l0_3 l3_4 l4_6 l6_7
private lemma o333 (g:Ctx):T g 0 3 4→T g 3 4 7→T g 4 7 8→False:=k5 g 0 3 4 7 8 l0_3 l3_4 l4_7 l7_8
private lemma o334 (g:Ctx):T g 0 3 4→T g 3 4 7→T g 4 7 10→False:=k5 g 0 3 4 7 10 l0_3 l3_4 l4_7 l7_10
private lemma o335 (g:Ctx):T g 0 3 4→T g 3 4 11→T g 4 11 12→False:=k5 g 0 3 4 11 12 l0_3 l3_4 l4_11 l11_12
private lemma o336 (g:Ctx):T g 0 3 5→T g 3 5 7→T g 5 7 8→False:=k5 g 0 3 5 7 8 l0_3 l3_5 l5_7 l7_8
private lemma o337 (g:Ctx):T g 0 3 5→T g 3 5 8→T g 5 8 10→False:=k5 g 0 3 5 8 10 l0_3 l3_5 l5_8 l8_10
private lemma o338 (g:Ctx):T g 0 3 7→T g 3 7 8→T g 7 8 12→False:=k5 g 0 3 7 8 12 l0_3 l3_7 l7_8 l8_12
private lemma o339 (g:Ctx):T g 0 3 7→T g 3 7 10→T g 7 10 13→False:=k5 g 0 3 7 10 13 l0_3 l3_7 l7_10 l10_13
private lemma o340 (g:Ctx):T g 0 3 7→T g 3 7 11→T g 7 11 13→False:=k5 g 0 3 7 11 13 l0_3 l3_7 l7_11 l11_13
private lemma o341 (g:Ctx):T g 0 4 6→T g 4 6 7→T g 6 7 10→False:=k5 g 0 4 6 7 10 l0_4 l4_6 l6_7 l7_10
private lemma o342 (g:Ctx):T g 0 4 6→T g 4 6 9→T g 6 9 10→False:=k5 g 0 4 6 9 10 l0_4 l4_6 l6_9 l9_10
private lemma o343 (g:Ctx):T g 0 4 6→T g 4 6 9→T g 6 9 11→False:=k5 g 0 4 6 9 11 l0_4 l4_6 l6_9 l9_11
private lemma o344 (g:Ctx):T g 0 4 6→T g 4 6 10→T g 6 10 11→False:=k5 g 0 4 6 10 11 l0_4 l4_6 l6_10 l10_11
private lemma o345 (g:Ctx):T g 0 4 10→T g 4 10 11→T g 10 11 13→False:=k5 g 0 4 10 11 13 l0_4 l4_10 l10_11 l11_13
private lemma o346 (g:Ctx):T g 0 5 6→T g 5 6 9→T g 6 9 11→False:=k5 g 0 5 6 9 11 l0_5 l5_6 l6_9 l9_11
private lemma o347 (g:Ctx):T g 0 5 7→T g 5 7 8→T g 7 8 10→False:=k5 g 0 5 7 8 10 l0_5 l5_7 l7_8 l8_10
private lemma o348 (g:Ctx):T g 0 5 7→T g 5 7 8→T g 7 8 13→False:=k5 g 0 5 7 8 13 l0_5 l5_7 l7_8 l8_13
private lemma o349 (g:Ctx):T g 0 5 7→T g 5 7 13→T g 7 13 14→False:=k5 g 0 5 7 13 14 l0_5 l5_7 l7_13 l13_14
private lemma o350 (g:Ctx):T g 1 2 4→T g 2 4 6→T g 4 6 7→False:=k5 g 1 2 4 6 7 l1_2 l2_4 l4_6 l6_7
private lemma o351 (g:Ctx):T g 1 2 4→T g 2 4 7→T g 4 7 8→False:=k5 g 1 2 4 7 8 l1_2 l2_4 l4_7 l7_8
private lemma o352 (g:Ctx):T g 1 2 4→T g 2 4 7→T g 4 7 10→False:=k5 g 1 2 4 7 10 l1_2 l2_4 l4_7 l7_10
private lemma o353 (g:Ctx):T g 1 2 5→T g 2 5 7→T g 5 7 8→False:=k5 g 1 2 5 7 8 l1_2 l2_5 l5_7 l7_8
private lemma o354 (g:Ctx):T g 1 2 5→T g 2 5 8→T g 5 8 10→False:=k5 g 1 2 5 8 10 l1_2 l2_5 l5_8 l8_10
private lemma o355 (g:Ctx):T g 1 2 7→T g 2 7 8→T g 7 8 10→False:=k5 g 1 2 7 8 10 l1_2 l2_7 l7_8 l8_10
private lemma o356 (g:Ctx):T g 1 2 7→T g 2 7 8→T g 7 8 12→False:=k5 g 1 2 7 8 12 l1_2 l2_7 l7_8 l8_12
private lemma o357 (g:Ctx):T g 1 2 7→T g 2 7 10→T g 7 10 11→False:=k5 g 1 2 7 10 11 l1_2 l2_7 l7_10 l10_11
private lemma o358 (g:Ctx):T g 1 2 7→T g 2 7 10→T g 7 10 12→False:=k5 g 1 2 7 10 12 l1_2 l2_7 l7_10 l10_12
private lemma o359 (g:Ctx):T g 1 2 7→T g 2 7 10→T g 7 10 13→False:=k5 g 1 2 7 10 13 l1_2 l2_7 l7_10 l10_13
private lemma o360 (g:Ctx):T g 1 2 7→T g 2 7 11→T g 7 11 13→False:=k5 g 1 2 7 11 13 l1_2 l2_7 l7_11 l11_13
private lemma o361 (g:Ctx):T g 1 3 4→T g 3 4 5→T g 4 5 10→False:=k5 g 1 3 4 5 10 l1_3 l3_4 l4_5 l5_10
private lemma o362 (g:Ctx):T g 1 3 4→T g 3 4 6→T g 4 6 7→False:=k5 g 1 3 4 6 7 l1_3 l3_4 l4_6 l6_7
private lemma o363 (g:Ctx):T g 1 3 4→T g 3 4 7→T g 4 7 8→False:=k5 g 1 3 4 7 8 l1_3 l3_4 l4_7 l7_8
private lemma o364 (g:Ctx):T g 1 3 4→T g 3 4 7→T g 4 7 10→False:=k5 g 1 3 4 7 10 l1_3 l3_4 l4_7 l7_10
private lemma o365 (g:Ctx):T g 1 3 5→T g 3 5 7→T g 5 7 8→False:=k5 g 1 3 5 7 8 l1_3 l3_5 l5_7 l7_8
private lemma o366 (g:Ctx):T g 1 3 5→T g 3 5 8→T g 5 8 10→False:=k5 g 1 3 5 8 10 l1_3 l3_5 l5_8 l8_10
private lemma o367 (g:Ctx):T g 1 3 5→T g 3 5 10→T g 5 10 13→False:=k5 g 1 3 5 10 13 l1_3 l3_5 l5_10 l10_13
private lemma o368 (g:Ctx):T g 1 3 5→T g 3 5 11→T g 5 11 13→False:=k5 g 1 3 5 11 13 l1_3 l3_5 l5_11 l11_13
private lemma o369 (g:Ctx):T g 1 3 6→T g 3 6 7→T g 6 7 10→False:=k5 g 1 3 6 7 10 l1_3 l3_6 l6_7 l7_10
private lemma o370 (g:Ctx):T g 1 3 6→T g 3 6 9→T g 6 9 11→False:=k5 g 1 3 6 9 11 l1_3 l3_6 l6_9 l9_11
private lemma o371 (g:Ctx):T g 1 3 7→T g 3 7 8→T g 7 8 10→False:=k5 g 1 3 7 8 10 l1_3 l3_7 l7_8 l8_10
private lemma o372 (g:Ctx):T g 1 3 7→T g 3 7 8→T g 7 8 13→False:=k5 g 1 3 7 8 13 l1_3 l3_7 l7_8 l8_13
private lemma o373 (g:Ctx):T g 1 3 7→T g 3 7 10→T g 7 10 12→False:=k5 g 1 3 7 10 12 l1_3 l3_7 l7_10 l10_12
private lemma o374 (g:Ctx):T g 1 3 7→T g 3 7 10→T g 7 10 13→False:=k5 g 1 3 7 10 13 l1_3 l3_7 l7_10 l10_13
private lemma o375 (g:Ctx):T g 1 3 7→T g 3 7 11→T g 7 11 13→False:=k5 g 1 3 7 11 13 l1_3 l3_7 l7_11 l11_13
private lemma o376 (g:Ctx):T g 1 4 5→T g 4 5 8→T g 5 8 10→False:=k5 g 1 4 5 8 10 l1_4 l4_5 l5_8 l8_10
private lemma o377 (g:Ctx):T g 1 4 6→T g 4 6 7→T g 6 7 11→False:=k5 g 1 4 6 7 11 l1_4 l4_6 l6_7 l7_11
private lemma o378 (g:Ctx):T g 1 4 6→T g 4 6 8→T g 6 8 10→False:=k5 g 1 4 6 8 10 l1_4 l4_6 l6_8 l8_10
private lemma o379 (g:Ctx):T g 1 4 6→T g 4 6 9→T g 6 9 11→False:=k5 g 1 4 6 9 11 l1_4 l4_6 l6_9 l9_11
private lemma o380 (g:Ctx):T g 1 4 7→T g 4 7 11→T g 7 11 13→False:=k5 g 1 4 7 11 13 l1_4 l4_7 l7_11 l11_13
private lemma o381 (g:Ctx):T g 1 5 6→T g 5 6 9→T g 6 9 11→False:=k5 g 1 5 6 9 11 l1_5 l5_6 l6_9 l9_11
private lemma o382 (g:Ctx):T g 1 5 7→T g 5 7 8→T g 7 8 10→False:=k5 g 1 5 7 8 10 l1_5 l5_7 l7_8 l8_10
private lemma o383 (g:Ctx):T g 1 5 7→T g 5 7 8→T g 7 8 13→False:=k5 g 1 5 7 8 13 l1_5 l5_7 l7_8 l8_13
private lemma o384 (g:Ctx):T g 1 5 7→T g 5 7 11→T g 7 11 13→False:=k5 g 1 5 7 11 13 l1_5 l5_7 l7_11 l11_13
private lemma o385 (g:Ctx):T g 1 5 7→T g 5 7 12→T g 7 12 13→False:=k5 g 1 5 7 12 13 l1_5 l5_7 l7_12 l12_13
private lemma o386 (g:Ctx):T g 1 5 10→T g 5 10 11→T g 10 11 13→False:=k5 g 1 5 10 11 13 l1_5 l5_10 l10_11 l11_13
private lemma o387 (g:Ctx):T g 1 9 10→T g 9 10 11→T g 10 11 13→False:=k5 g 1 9 10 11 13 l1_9 l9_10 l10_11 l11_13
private lemma o388 (g:Ctx):T g 2 3 4→T g 3 4 5→T g 4 5 8→False:=k5 g 2 3 4 5 8 l2_3 l3_4 l4_5 l5_8
private lemma o389 (g:Ctx):T g 2 3 4→T g 3 4 5→T g 4 5 10→False:=k5 g 2 3 4 5 10 l2_3 l3_4 l4_5 l5_10
private lemma o390 (g:Ctx):T g 2 3 4→T g 3 4 6→T g 4 6 7→False:=k5 g 2 3 4 6 7 l2_3 l3_4 l4_6 l6_7
private lemma o391 (g:Ctx):T g 2 3 4→T g 3 4 6→T g 4 6 8→False:=k5 g 2 3 4 6 8 l2_3 l3_4 l4_6 l6_8
private lemma o392 (g:Ctx):T g 2 3 4→T g 3 4 6→T g 4 6 11→False:=k5 g 2 3 4 6 11 l2_3 l3_4 l4_6 l6_11
private lemma o393 (g:Ctx):T g 2 3 4→T g 3 4 7→T g 4 7 8→False:=k5 g 2 3 4 7 8 l2_3 l3_4 l4_7 l7_8
private lemma o394 (g:Ctx):T g 2 3 4→T g 3 4 7→T g 4 7 10→False:=k5 g 2 3 4 7 10 l2_3 l3_4 l4_7 l7_10
private lemma o395 (g:Ctx):T g 2 3 4→T g 3 4 7→T g 4 7 12→False:=k5 g 2 3 4 7 12 l2_3 l3_4 l4_7 l7_12
private lemma o396 (g:Ctx):T g 2 3 4→T g 3 4 7→T g 4 7 13→False:=k5 g 2 3 4 7 13 l2_3 l3_4 l4_7 l7_13
private lemma o397 (g:Ctx):T g 2 3 4→T g 3 4 8→T g 4 8 12→False:=k5 g 2 3 4 8 12 l2_3 l3_4 l4_8 l8_12
private lemma o398 (g:Ctx):T g 2 3 4→T g 3 4 9→T g 4 9 10→False:=k5 g 2 3 4 9 10 l2_3 l3_4 l4_9 l9_10
private lemma o399 (g:Ctx):T g 2 3 4→T g 3 4 9→T g 4 9 11→False:=k5 g 2 3 4 9 11 l2_3 l3_4 l4_9 l9_11
private lemma o400 (g:Ctx):T g 2 3 5→T g 3 5 7→T g 5 7 8→False:=k5 g 2 3 5 7 8 l2_3 l3_5 l5_7 l7_8
private lemma o401 (g:Ctx):T g 2 3 5→T g 3 5 8→T g 5 8 10→False:=k5 g 2 3 5 8 10 l2_3 l3_5 l5_8 l8_10
private lemma o402 (g:Ctx):T g 2 3 5→T g 3 5 10→T g 5 10 11→False:=k5 g 2 3 5 10 11 l2_3 l3_5 l5_10 l10_11
private lemma o403 (g:Ctx):T g 2 3 5→T g 3 5 11→T g 5 11 12→False:=k5 g 2 3 5 11 12 l2_3 l3_5 l5_11 l11_12
private lemma o404 (g:Ctx):T g 2 3 5→T g 3 5 11→T g 5 11 13→False:=k5 g 2 3 5 11 13 l2_3 l3_5 l5_11 l11_13
private lemma o405 (g:Ctx):T g 2 3 6→T g 3 6 7→T g 6 7 10→False:=k5 g 2 3 6 7 10 l2_3 l3_6 l6_7 l7_10
private lemma o406 (g:Ctx):T g 2 3 6→T g 3 6 7→T g 6 7 12→False:=k5 g 2 3 6 7 12 l2_3 l3_6 l6_7 l7_12
private lemma o407 (g:Ctx):T g 2 3 6→T g 3 6 8→T g 6 8 10→False:=k5 g 2 3 6 8 10 l2_3 l3_6 l6_8 l8_10
private lemma o408 (g:Ctx):T g 2 3 6→T g 3 6 9→T g 6 9 10→False:=k5 g 2 3 6 9 10 l2_3 l3_6 l6_9 l9_10
private lemma o409 (g:Ctx):T g 2 3 6→T g 3 6 9→T g 6 9 11→False:=k5 g 2 3 6 9 11 l2_3 l3_6 l6_9 l9_11
private lemma o410 (g:Ctx):T g 2 3 6→T g 3 6 10→T g 6 10 11→False:=k5 g 2 3 6 10 11 l2_3 l3_6 l6_10 l10_11
private lemma o411 (g:Ctx):T g 2 3 6→T g 3 6 10→T g 6 10 12→False:=k5 g 2 3 6 10 12 l2_3 l3_6 l6_10 l10_12
private lemma o412 (g:Ctx):T g 2 3 6→T g 3 6 11→T g 6 11 12→False:=k5 g 2 3 6 11 12 l2_3 l3_6 l6_11 l11_12
private lemma o413 (g:Ctx):T g 2 3 7→T g 3 7 8→T g 7 8 10→False:=k5 g 2 3 7 8 10 l2_3 l3_7 l7_8 l8_10
private lemma o414 (g:Ctx):T g 2 3 7→T g 3 7 8→T g 7 8 12→False:=k5 g 2 3 7 8 12 l2_3 l3_7 l7_8 l8_12
private lemma o415 (g:Ctx):T g 2 3 7→T g 3 7 8→T g 7 8 13→False:=k5 g 2 3 7 8 13 l2_3 l3_7 l7_8 l8_13
private lemma o416 (g:Ctx):T g 2 3 7→T g 3 7 10→T g 7 10 11→False:=k5 g 2 3 7 10 11 l2_3 l3_7 l7_10 l10_11
private lemma o417 (g:Ctx):T g 2 3 7→T g 3 7 10→T g 7 10 12→False:=k5 g 2 3 7 10 12 l2_3 l3_7 l7_10 l10_12
private lemma o418 (g:Ctx):T g 2 3 7→T g 3 7 10→T g 7 10 13→False:=k5 g 2 3 7 10 13 l2_3 l3_7 l7_10 l10_13
private lemma o419 (g:Ctx):T g 2 3 7→T g 3 7 11→T g 7 11 12→False:=k5 g 2 3 7 11 12 l2_3 l3_7 l7_11 l11_12
private lemma o420 (g:Ctx):T g 2 3 7→T g 3 7 11→T g 7 11 13→False:=k5 g 2 3 7 11 13 l2_3 l3_7 l7_11 l11_13
private lemma o421 (g:Ctx):T g 2 3 7→T g 3 7 13→T g 7 13 14→False:=k5 g 2 3 7 13 14 l2_3 l3_7 l7_13 l13_14
private lemma o422 (g:Ctx):T g 2 3 10→T g 3 10 11→T g 10 11 12→False:=k5 g 2 3 10 11 12 l2_3 l3_10 l10_11 l11_12
private lemma o423 (g:Ctx):T g 2 3 10→T g 3 10 11→T g 10 11 13→False:=k5 g 2 3 10 11 13 l2_3 l3_10 l10_11 l11_13
private lemma o424 (g:Ctx):T g 2 4 5→T g 4 5 7→T g 5 7 8→False:=k5 g 2 4 5 7 8 l2_4 l4_5 l5_7 l7_8
private lemma o425 (g:Ctx):T g 2 4 5→T g 4 5 8→T g 5 8 10→False:=k5 g 2 4 5 8 10 l2_4 l4_5 l5_8 l8_10
private lemma o426 (g:Ctx):T g 2 4 5→T g 4 5 10→T g 5 10 11→False:=k5 g 2 4 5 10 11 l2_4 l4_5 l5_10 l10_11
private lemma o427 (g:Ctx):T g 2 4 5→T g 4 5 11→T g 5 11 13→False:=k5 g 2 4 5 11 13 l2_4 l4_5 l5_11 l11_13
private lemma o428 (g:Ctx):T g 2 4 6→T g 4 6 7→T g 6 7 10→False:=k5 g 2 4 6 7 10 l2_4 l4_6 l6_7 l7_10
private lemma o429 (g:Ctx):T g 2 4 6→T g 4 6 7→T g 6 7 11→False:=k5 g 2 4 6 7 11 l2_4 l4_6 l6_7 l7_11
private lemma o430 (g:Ctx):T g 2 4 6→T g 4 6 8→T g 6 8 10→False:=k5 g 2 4 6 8 10 l2_4 l4_6 l6_8 l8_10
private lemma o431 (g:Ctx):T g 2 4 6→T g 4 6 8→T g 6 8 12→False:=k5 g 2 4 6 8 12 l2_4 l4_6 l6_8 l8_12
private lemma o432 (g:Ctx):T g 2 4 6→T g 4 6 9→T g 6 9 10→False:=k5 g 2 4 6 9 10 l2_4 l4_6 l6_9 l9_10
private lemma o433 (g:Ctx):T g 2 4 6→T g 4 6 9→T g 6 9 11→False:=k5 g 2 4 6 9 11 l2_4 l4_6 l6_9 l9_11
private lemma o434 (g:Ctx):T g 2 4 6→T g 4 6 10→T g 6 10 11→False:=k5 g 2 4 6 10 11 l2_4 l4_6 l6_10 l10_11
private lemma o435 (g:Ctx):T g 2 4 6→T g 4 6 10→T g 6 10 12→False:=k5 g 2 4 6 10 12 l2_4 l4_6 l6_10 l10_12
private lemma o436 (g:Ctx):T g 2 4 6→T g 4 6 10→T g 6 10 13→False:=k5 g 2 4 6 10 13 l2_4 l4_6 l6_10 l10_13
private lemma o437 (g:Ctx):T g 2 4 6→T g 4 6 11→T g 6 11 12→False:=k5 g 2 4 6 11 12 l2_4 l4_6 l6_11 l11_12
private lemma o438 (g:Ctx):T g 2 4 6→T g 4 6 11→T g 6 11 13→False:=k5 g 2 4 6 11 13 l2_4 l4_6 l6_11 l11_13
private lemma o439 (g:Ctx):T g 2 4 7→T g 4 7 8→T g 7 8 10→False:=k5 g 2 4 7 8 10 l2_4 l4_7 l7_8 l8_10
private lemma o440 (g:Ctx):T g 2 4 7→T g 4 7 8→T g 7 8 12→False:=k5 g 2 4 7 8 12 l2_4 l4_7 l7_8 l8_12
private lemma o441 (g:Ctx):T g 2 4 7→T g 4 7 8→T g 7 8 13→False:=k5 g 2 4 7 8 13 l2_4 l4_7 l7_8 l8_13
private lemma o442 (g:Ctx):T g 2 4 7→T g 4 7 9→T g 7 9 11→False:=k5 g 2 4 7 9 11 l2_4 l4_7 l7_9 l9_11
private lemma o443 (g:Ctx):T g 2 4 7→T g 4 7 9→T g 7 9 12→False:=k5 g 2 4 7 9 12 l2_4 l4_7 l7_9 l9_12
private lemma o444 (g:Ctx):T g 2 4 7→T g 4 7 10→T g 7 10 11→False:=k5 g 2 4 7 10 11 l2_4 l4_7 l7_10 l10_11
private lemma o445 (g:Ctx):T g 2 4 7→T g 4 7 10→T g 7 10 12→False:=k5 g 2 4 7 10 12 l2_4 l4_7 l7_10 l10_12
private lemma o446 (g:Ctx):T g 2 4 7→T g 4 7 10→T g 7 10 13→False:=k5 g 2 4 7 10 13 l2_4 l4_7 l7_10 l10_13
private lemma o447 (g:Ctx):T g 2 4 7→T g 4 7 11→T g 7 11 12→False:=k5 g 2 4 7 11 12 l2_4 l4_7 l7_11 l11_12
private lemma o448 (g:Ctx):T g 2 4 7→T g 4 7 11→T g 7 11 13→False:=k5 g 2 4 7 11 13 l2_4 l4_7 l7_11 l11_13
private lemma o449 (g:Ctx):T g 2 4 7→T g 4 7 12→T g 7 12 13→False:=k5 g 2 4 7 12 13 l2_4 l4_7 l7_12 l12_13
private lemma o450 (g:Ctx):T g 2 4 7→T g 4 7 13→T g 7 13 14→False:=k5 g 2 4 7 13 14 l2_4 l4_7 l7_13 l13_14
private lemma o451 (g:Ctx):T g 2 4 10→T g 4 10 11→T g 10 11 13→False:=k5 g 2 4 10 11 13 l2_4 l4_10 l10_11 l11_13
private lemma o452 (g:Ctx):T g 2 5 6→T g 5 6 9→T g 6 9 10→False:=k5 g 2 5 6 9 10 l2_5 l5_6 l6_9 l9_10
private lemma o453 (g:Ctx):T g 2 5 6→T g 5 6 9→T g 6 9 11→False:=k5 g 2 5 6 9 11 l2_5 l5_6 l6_9 l9_11
private lemma o454 (g:Ctx):T g 2 5 7→T g 5 7 8→T g 7 8 10→False:=k5 g 2 5 7 8 10 l2_5 l5_7 l7_8 l8_10
private lemma o455 (g:Ctx):T g 2 5 7→T g 5 7 8→T g 7 8 12→False:=k5 g 2 5 7 8 12 l2_5 l5_7 l7_8 l8_12
private lemma o456 (g:Ctx):T g 2 5 7→T g 5 7 8→T g 7 8 13→False:=k5 g 2 5 7 8 13 l2_5 l5_7 l7_8 l8_13
private lemma o457 (g:Ctx):T g 2 5 7→T g 5 7 9→T g 7 9 11→False:=k5 g 2 5 7 9 11 l2_5 l5_7 l7_9 l9_11
private lemma o458 (g:Ctx):T g 2 5 7→T g 5 7 9→T g 7 9 12→False:=k5 g 2 5 7 9 12 l2_5 l5_7 l7_9 l9_12
private lemma o459 (g:Ctx):T g 2 5 7→T g 5 7 10→T g 7 10 11→False:=k5 g 2 5 7 10 11 l2_5 l5_7 l7_10 l10_11
private lemma o460 (g:Ctx):T g 2 5 7→T g 5 7 10→T g 7 10 12→False:=k5 g 2 5 7 10 12 l2_5 l5_7 l7_10 l10_12
private lemma o461 (g:Ctx):T g 2 5 7→T g 5 7 10→T g 7 10 13→False:=k5 g 2 5 7 10 13 l2_5 l5_7 l7_10 l10_13
private lemma o462 (g:Ctx):T g 2 5 7→T g 5 7 11→T g 7 11 12→False:=k5 g 2 5 7 11 12 l2_5 l5_7 l7_11 l11_12
private lemma o463 (g:Ctx):T g 2 5 7→T g 5 7 11→T g 7 11 13→False:=k5 g 2 5 7 11 13 l2_5 l5_7 l7_11 l11_13
private lemma o464 (g:Ctx):T g 2 5 7→T g 5 7 12→T g 7 12 13→False:=k5 g 2 5 7 12 13 l2_5 l5_7 l7_12 l12_13
private lemma o465 (g:Ctx):T g 2 5 7→T g 5 7 13→T g 7 13 14→False:=k5 g 2 5 7 13 14 l2_5 l5_7 l7_13 l13_14
private lemma o466 (g:Ctx):T g 2 5 8→T g 5 8 13→T g 8 13 14→False:=k5 g 2 5 8 13 14 l2_5 l5_8 l8_13 l13_14
private lemma o467 (g:Ctx):T g 2 5 10→T g 5 10 11→T g 10 11 12→False:=k5 g 2 5 10 11 12 l2_5 l5_10 l10_11 l11_12
private lemma o468 (g:Ctx):T g 2 5 10→T g 5 10 11→T g 10 11 13→False:=k5 g 2 5 10 11 13 l2_5 l5_10 l10_11 l11_13
private lemma o469 (g:Ctx):T g 2 5 11→T g 5 11 12→T g 11 12 13→False:=k5 g 2 5 11 12 13 l2_5 l5_11 l11_12 l12_13
private lemma o470 (g:Ctx):T g 2 6 8→T g 6 8 10→T g 8 10 12→False:=k5 g 2 6 8 10 12 l2_6 l6_8 l8_10 l10_12
private lemma o471 (g:Ctx):T g 2 6 9→T g 6 9 10→T g 9 10 12→False:=k5 g 2 6 9 10 12 l2_6 l6_9 l9_10 l10_12
private lemma o472 (g:Ctx):T g 2 6 11→T g 6 11 12→T g 11 12 13→False:=k5 g 2 6 11 12 13 l2_6 l6_11 l11_12 l12_13
private lemma o473 (g:Ctx):T g 2 7 8→T g 7 8 10→T g 8 10 13→False:=k5 g 2 7 8 10 13 l2_7 l7_8 l8_10 l10_13
private lemma o474 (g:Ctx):T g 2 7 10→T g 7 10 11→T g 10 11 12→False:=k5 g 2 7 10 11 12 l2_7 l7_10 l10_11 l11_12
private lemma o475 (g:Ctx):T g 2 7 10→T g 7 10 12→T g 10 12 13→False:=k5 g 2 7 10 12 13 l2_7 l7_10 l10_12 l12_13
private lemma o476 (g:Ctx):T g 2 7 11→T g 7 11 12→T g 11 12 13→False:=k5 g 2 7 11 12 13 l2_7 l7_11 l11_12 l12_13
private lemma o477 (g:Ctx):T g 2 8 11→T g 8 11 12→T g 11 12 13→False:=k5 g 2 8 11 12 13 l2_8 l8_11 l11_12 l12_13
private lemma o478 (g:Ctx):T g 3 4 5→T g 4 5 7→T g 5 7 8→False:=k5 g 3 4 5 7 8 l3_4 l4_5 l5_7 l7_8
private lemma o479 (g:Ctx):T g 3 4 5→T g 4 5 8→T g 5 8 10→False:=k5 g 3 4 5 8 10 l3_4 l4_5 l5_8 l8_10
private lemma o480 (g:Ctx):T g 3 4 6→T g 4 6 7→T g 6 7 10→False:=k5 g 3 4 6 7 10 l3_4 l4_6 l6_7 l7_10
private lemma o481 (g:Ctx):T g 3 4 6→T g 4 6 7→T g 6 7 12→False:=k5 g 3 4 6 7 12 l3_4 l4_6 l6_7 l7_12
private lemma o482 (g:Ctx):T g 3 4 6→T g 4 6 7→T g 6 7 13→False:=k5 g 3 4 6 7 13 l3_4 l4_6 l6_7 l7_13
private lemma o483 (g:Ctx):T g 3 4 6→T g 4 6 8→T g 6 8 10→False:=k5 g 3 4 6 8 10 l3_4 l4_6 l6_8 l8_10
private lemma o484 (g:Ctx):T g 3 4 6→T g 4 6 9→T g 6 9 10→False:=k5 g 3 4 6 9 10 l3_4 l4_6 l6_9 l9_10
private lemma o485 (g:Ctx):T g 3 4 6→T g 4 6 9→T g 6 9 11→False:=k5 g 3 4 6 9 11 l3_4 l4_6 l6_9 l9_11
private lemma o486 (g:Ctx):T g 3 4 6→T g 4 6 9→T g 6 9 14→False:=k5 g 3 4 6 9 14 l3_4 l4_6 l6_9 l9_14
private lemma o487 (g:Ctx):T g 3 4 6→T g 4 6 10→T g 6 10 11→False:=k5 g 3 4 6 10 11 l3_4 l4_6 l6_10 l10_11
private lemma o488 (g:Ctx):T g 3 4 6→T g 4 6 11→T g 6 11 12→False:=k5 g 3 4 6 11 12 l3_4 l4_6 l6_11 l11_12
private lemma o489 (g:Ctx):T g 3 4 6→T g 4 6 11→T g 6 11 13→False:=k5 g 3 4 6 11 13 l3_4 l4_6 l6_11 l11_13
private lemma o490 (g:Ctx):T g 3 4 8→T g 4 8 12→T g 8 12 13→False:=k5 g 3 4 8 12 13 l3_4 l4_8 l8_12 l12_13
private lemma o491 (g:Ctx):T g 3 4 9→T g 4 9 10→T g 9 10 11→False:=k5 g 3 4 9 10 11 l3_4 l4_9 l9_10 l10_11
private lemma o492 (g:Ctx):T g 3 4 9→T g 4 9 11→T g 9 11 12→False:=k5 g 3 4 9 11 12 l3_4 l4_9 l9_11 l11_12
private lemma o493 (g:Ctx):T g 3 4 10→T g 4 10 11→T g 10 11 13→False:=k5 g 3 4 10 11 13 l3_4 l4_10 l10_11 l11_13
private lemma o494 (g:Ctx):T g 3 4 11→T g 4 11 12→T g 11 12 13→False:=k5 g 3 4 11 12 13 l3_4 l4_11 l11_12 l12_13
private lemma o495 (g:Ctx):T g 3 5 6→T g 5 6 9→T g 6 9 10→False:=k5 g 3 5 6 9 10 l3_5 l5_6 l6_9 l9_10
private lemma o496 (g:Ctx):T g 3 5 6→T g 5 6 9→T g 6 9 11→False:=k5 g 3 5 6 9 11 l3_5 l5_6 l6_9 l9_11
private lemma o497 (g:Ctx):T g 3 5 7→T g 5 7 8→T g 7 8 10→False:=k5 g 3 5 7 8 10 l3_5 l5_7 l7_8 l8_10
private lemma o498 (g:Ctx):T g 3 5 7→T g 5 7 8→T g 7 8 12→False:=k5 g 3 5 7 8 12 l3_5 l5_7 l7_8 l8_12
private lemma o499 (g:Ctx):T g 3 5 7→T g 5 7 8→T g 7 8 13→False:=k5 g 3 5 7 8 13 l3_5 l5_7 l7_8 l8_13
private lemma o500 (g:Ctx):T g 3 5 7→T g 5 7 9→T g 7 9 11→False:=k5 g 3 5 7 9 11 l3_5 l5_7 l7_9 l9_11
private lemma o501 (g:Ctx):T g 3 5 7→T g 5 7 10→T g 7 10 11→False:=k5 g 3 5 7 10 11 l3_5 l5_7 l7_10 l10_11
private lemma o502 (g:Ctx):T g 3 5 7→T g 5 7 11→T g 7 11 12→False:=k5 g 3 5 7 11 12 l3_5 l5_7 l7_11 l11_12
private lemma o503 (g:Ctx):T g 3 5 7→T g 5 7 11→T g 7 11 13→False:=k5 g 3 5 7 11 13 l3_5 l5_7 l7_11 l11_13
private lemma o504 (g:Ctx):T g 3 5 7→T g 5 7 12→T g 7 12 13→False:=k5 g 3 5 7 12 13 l3_5 l5_7 l7_12 l12_13
private lemma o505 (g:Ctx):T g 3 5 10→T g 5 10 11→T g 10 11 13→False:=k5 g 3 5 10 11 13 l3_5 l5_10 l10_11 l11_13
private lemma o506 (g:Ctx):T g 3 5 11→T g 5 11 12→T g 11 12 13→False:=k5 g 3 5 11 12 13 l3_5 l5_11 l11_12 l12_13
private lemma o507 (g:Ctx):T g 3 6 9→T g 6 9 10→T g 9 10 11→False:=k5 g 3 6 9 10 11 l3_6 l6_9 l9_10 l10_11
private lemma o508 (g:Ctx):T g 3 6 9→T g 6 9 11→T g 9 11 12→False:=k5 g 3 6 9 11 12 l3_6 l6_9 l9_11 l11_12
private lemma o509 (g:Ctx):T g 3 6 9→T g 6 9 11→T g 9 11 13→False:=k5 g 3 6 9 11 13 l3_6 l6_9 l9_11 l11_13
private lemma o510 (g:Ctx):T g 3 6 9→T g 6 9 11→T g 9 11 15→False:=k5 g 3 6 9 11 15 l3_6 l6_9 l9_11 l11_15
private lemma o511 (g:Ctx):T g 3 6 9→T g 6 9 12→T g 9 12 13→False:=k5 g 3 6 9 12 13 l3_6 l6_9 l9_12 l12_13
private lemma o512 (g:Ctx):T g 3 6 9→T g 6 9 14→T g 9 14 15→False:=k5 g 3 6 9 14 15 l3_6 l6_9 l9_14 l14_15
private lemma o513 (g:Ctx):T g 3 6 11→T g 6 11 12→T g 11 12 13→False:=k5 g 3 6 11 12 13 l3_6 l6_11 l11_12 l12_13
private lemma o514 (g:Ctx):T g 3 7 8→T g 7 8 10→T g 8 10 12→False:=k5 g 3 7 8 10 12 l3_7 l7_8 l8_10 l10_12
private lemma o515 (g:Ctx):T g 3 7 10→T g 7 10 11→T g 10 11 12→False:=k5 g 3 7 10 11 12 l3_7 l7_10 l10_11 l11_12
private lemma o516 (g:Ctx):T g 3 7 10→T g 7 10 12→T g 10 12 13→False:=k5 g 3 7 10 12 13 l3_7 l7_10 l10_12 l12_13
private lemma o517 (g:Ctx):T g 3 7 11→T g 7 11 12→T g 11 12 13→False:=k5 g 3 7 11 12 13 l3_7 l7_11 l11_12 l12_13
private lemma o518 (g:Ctx):T g 3 8 11→T g 8 11 12→T g 11 12 13→False:=k5 g 3 8 11 12 13 l3_8 l8_11 l11_12 l12_13
private lemma o519 (g:Ctx):T g 3 9 10→T g 9 10 11→T g 10 11 13→False:=k5 g 3 9 10 11 13 l3_9 l9_10 l10_11 l11_13
private lemma o520 (g:Ctx):T g 4 5 6→T g 5 6 9→T g 6 9 10→False:=k5 g 4 5 6 9 10 l4_5 l5_6 l6_9 l9_10
private lemma o521 (g:Ctx):T g 4 5 6→T g 5 6 9→T g 6 9 11→False:=k5 g 4 5 6 9 11 l4_5 l5_6 l6_9 l9_11
private lemma o522 (g:Ctx):T g 4 5 7→T g 5 7 8→T g 7 8 10→False:=k5 g 4 5 7 8 10 l4_5 l5_7 l7_8 l8_10
private lemma o523 (g:Ctx):T g 4 5 9→T g 5 9 10→T g 9 10 11→False:=k5 g 4 5 9 10 11 l4_5 l5_9 l9_10 l10_11
private lemma o524 (g:Ctx):T g 4 5 10→T g 5 10 11→T g 10 11 13→False:=k5 g 4 5 10 11 13 l4_5 l5_10 l10_11 l11_13
private lemma o525 (g:Ctx):T g 4 6 9→T g 6 9 10→T g 9 10 11→False:=k5 g 4 6 9 10 11 l4_6 l6_9 l9_10 l10_11
private lemma o526 (g:Ctx):T g 4 6 9→T g 6 9 10→T g 9 10 12→False:=k5 g 4 6 9 10 12 l4_6 l6_9 l9_10 l10_12
private lemma o527 (g:Ctx):T g 4 6 9→T g 6 9 11→T g 9 11 12→False:=k5 g 4 6 9 11 12 l4_6 l6_9 l9_11 l11_12
private lemma o528 (g:Ctx):T g 4 6 9→T g 6 9 11→T g 9 11 13→False:=k5 g 4 6 9 11 13 l4_6 l6_9 l9_11 l11_13
private lemma o529 (g:Ctx):T g 4 6 9→T g 6 9 12→T g 9 12 13→False:=k5 g 4 6 9 12 13 l4_6 l6_9 l9_12 l12_13
private lemma o530 (g:Ctx):T g 4 6 11→T g 6 11 12→T g 11 12 13→False:=k5 g 4 6 11 12 13 l4_6 l6_11 l11_12 l12_13
private lemma o531 (g:Ctx):T g 4 6 11→T g 6 11 13→T g 11 13 14→False:=k5 g 4 6 11 13 14 l4_6 l6_11 l11_13 l13_14
private lemma o532 (g:Ctx):T g 4 8 9→T g 8 9 10→T g 9 10 11→False:=k5 g 4 8 9 10 11 l4_8 l8_9 l9_10 l10_11
private lemma o533 (g:Ctx):T g 4 8 11→T g 8 11 12→T g 11 12 13→False:=k5 g 4 8 11 12 13 l4_8 l8_11 l11_12 l12_13
private lemma o534 (g:Ctx):T g 4 8 12→T g 8 12 13→T g 12 13 15→False:=k5 g 4 8 12 13 15 l4_8 l8_12 l12_13 l13_15
private lemma o535 (g:Ctx):T g 4 9 11→T g 9 11 12→T g 11 12 13→False:=k5 g 4 9 11 12 13 l4_9 l9_11 l11_12 l12_13
private lemma o536 (g:Ctx):T g 4 10 11→T g 10 11 12→T g 11 12 13→False:=k5 g 4 10 11 12 13 l4_10 l10_11 l11_12 l12_13
private lemma o537 (g:Ctx):T g 4 10 11→T g 10 11 13→T g 11 13 14→False:=k5 g 4 10 11 13 14 l4_10 l10_11 l11_13 l13_14
private lemma o538 (g:Ctx):T g 5 6 8→T g 6 8 10→T g 8 10 12→False:=k5 g 5 6 8 10 12 l5_6 l6_8 l8_10 l10_12
private lemma o539 (g:Ctx):T g 5 6 8→T g 6 8 10→T g 8 10 13→False:=k5 g 5 6 8 10 13 l5_6 l6_8 l8_10 l10_13
private lemma o540 (g:Ctx):T g 5 6 9→T g 6 9 10→T g 9 10 11→False:=k5 g 5 6 9 10 11 l5_6 l6_9 l9_10 l10_11
private lemma o541 (g:Ctx):T g 5 6 9→T g 6 9 10→T g 9 10 12→False:=k5 g 5 6 9 10 12 l5_6 l6_9 l9_10 l10_12
private lemma o542 (g:Ctx):T g 5 6 9→T g 6 9 10→T g 9 10 15→False:=k5 g 5 6 9 10 15 l5_6 l6_9 l9_10 l10_15
private lemma o543 (g:Ctx):T g 5 6 9→T g 6 9 11→T g 9 11 12→False:=k5 g 5 6 9 11 12 l5_6 l6_9 l9_11 l11_12
private lemma o544 (g:Ctx):T g 5 6 9→T g 6 9 11→T g 9 11 13→False:=k5 g 5 6 9 11 13 l5_6 l6_9 l9_11 l11_13
private lemma o545 (g:Ctx):T g 5 6 9→T g 6 9 11→T g 9 11 15→False:=k5 g 5 6 9 11 15 l5_6 l6_9 l9_11 l11_15
private lemma o546 (g:Ctx):T g 5 6 9→T g 6 9 12→T g 9 12 13→False:=k5 g 5 6 9 12 13 l5_6 l6_9 l9_12 l12_13
private lemma o547 (g:Ctx):T g 5 6 9→T g 6 9 12→T g 9 12 15→False:=k5 g 5 6 9 12 15 l5_6 l6_9 l9_12 l12_15
private lemma o548 (g:Ctx):T g 5 6 9→T g 6 9 14→T g 9 14 15→False:=k5 g 5 6 9 14 15 l5_6 l6_9 l9_14 l14_15
private lemma o549 (g:Ctx):T g 5 6 10→T g 6 10 11→T g 10 11 12→False:=k5 g 5 6 10 11 12 l5_6 l6_10 l10_11 l11_12
private lemma o550 (g:Ctx):T g 5 6 10→T g 6 10 11→T g 10 11 13→False:=k5 g 5 6 10 11 13 l5_6 l6_10 l10_11 l11_13
private lemma o551 (g:Ctx):T g 5 6 10→T g 6 10 12→T g 10 12 13→False:=k5 g 5 6 10 12 13 l5_6 l6_10 l10_12 l12_13
private lemma o552 (g:Ctx):T g 5 6 11→T g 6 11 12→T g 11 12 13→False:=k5 g 5 6 11 12 13 l5_6 l6_11 l11_12 l12_13
private lemma o553 (g:Ctx):T g 5 6 11→T g 6 11 14→T g 11 14 15→False:=k5 g 5 6 11 14 15 l5_6 l6_11 l11_14 l14_15
private lemma o554 (g:Ctx):T g 5 6 12→T g 6 12 13→T g 12 13 15→False:=k5 g 5 6 12 13 15 l5_6 l6_12 l12_13 l13_15
private lemma o555 (g:Ctx):T g 5 6 13→T g 6 13 14→T g 13 14 15→False:=k5 g 5 6 13 14 15 l5_6 l6_13 l13_14 l14_15
private lemma o556 (g:Ctx):T g 5 7 8→T g 7 8 10→T g 8 10 12→False:=k5 g 5 7 8 10 12 l5_7 l7_8 l8_10 l10_12
private lemma o557 (g:Ctx):T g 5 7 8→T g 7 8 10→T g 8 10 13→False:=k5 g 5 7 8 10 13 l5_7 l7_8 l8_10 l10_13
private lemma o558 (g:Ctx):T g 5 7 8→T g 7 8 12→T g 8 12 13→False:=k5 g 5 7 8 12 13 l5_7 l7_8 l8_12 l12_13
private lemma o559 (g:Ctx):T g 5 7 8→T g 7 8 13→T g 8 13 14→False:=k5 g 5 7 8 13 14 l5_7 l7_8 l8_13 l13_14
private lemma o560 (g:Ctx):T g 5 7 9→T g 7 9 10→T g 9 10 11→False:=k5 g 5 7 9 10 11 l5_7 l7_9 l9_10 l10_11
private lemma o561 (g:Ctx):T g 5 7 10→T g 7 10 11→T g 10 11 12→False:=k5 g 5 7 10 11 12 l5_7 l7_10 l10_11 l11_12
private lemma o562 (g:Ctx):T g 5 7 10→T g 7 10 11→T g 10 11 13→False:=k5 g 5 7 10 11 13 l5_7 l7_10 l10_11 l11_13
private lemma o563 (g:Ctx):T g 5 7 10→T g 7 10 12→T g 10 12 13→False:=k5 g 5 7 10 12 13 l5_7 l7_10 l10_12 l12_13
private lemma o564 (g:Ctx):T g 5 7 10→T g 7 10 13→T g 10 13 14→False:=k5 g 5 7 10 13 14 l5_7 l7_10 l10_13 l13_14
private lemma o565 (g:Ctx):T g 5 7 10→T g 7 10 13→T g 10 13 15→False:=k5 g 5 7 10 13 15 l5_7 l7_10 l10_13 l13_15
private lemma o566 (g:Ctx):T g 5 7 11→T g 7 11 12→T g 11 12 13→False:=k5 g 5 7 11 12 13 l5_7 l7_11 l11_12 l12_13
private lemma o567 (g:Ctx):T g 5 7 11→T g 7 11 13→T g 11 13 14→False:=k5 g 5 7 11 13 14 l5_7 l7_11 l11_13 l13_14
private lemma o568 (g:Ctx):T g 5 7 11→T g 7 11 13→T g 11 13 15→False:=k5 g 5 7 11 13 15 l5_7 l7_11 l11_13 l13_15
private lemma o569 (g:Ctx):T g 5 7 12→T g 7 12 13→T g 12 13 15→False:=k5 g 5 7 12 13 15 l5_7 l7_12 l12_13 l13_15
private lemma o570 (g:Ctx):T g 5 7 13→T g 7 13 14→T g 13 14 15→False:=k5 g 5 7 13 14 15 l5_7 l7_13 l13_14 l14_15
private lemma o571 (g:Ctx):T g 5 8 10→T g 8 10 11→T g 10 11 12→False:=k5 g 5 8 10 11 12 l5_8 l8_10 l10_11 l11_12
private lemma o572 (g:Ctx):T g 5 8 10→T g 8 10 11→T g 10 11 13→False:=k5 g 5 8 10 11 13 l5_8 l8_10 l10_11 l11_13
private lemma o573 (g:Ctx):T g 5 8 10→T g 8 10 11→T g 10 11 14→False:=k5 g 5 8 10 11 14 l5_8 l8_10 l10_11 l11_14
private lemma o574 (g:Ctx):T g 5 8 11→T g 8 11 12→T g 11 12 13→False:=k5 g 5 8 11 12 13 l5_8 l8_11 l11_12 l12_13
private lemma o575 (g:Ctx):T g 5 8 12→T g 8 12 13→T g 12 13 15→False:=k5 g 5 8 12 13 15 l5_8 l8_12 l12_13 l13_15
private lemma o576 (g:Ctx):T g 5 8 13→T g 8 13 14→T g 13 14 15→False:=k5 g 5 8 13 14 15 l5_8 l8_13 l13_14 l14_15
private lemma o577 (g:Ctx):T g 5 10 12→T g 10 12 13→T g 12 13 15→False:=k5 g 5 10 12 13 15 l5_10 l10_12 l12_13 l13_15
private lemma o578 (g:Ctx):T g 5 10 13→T g 10 13 14→T g 13 14 15→False:=k5 g 5 10 13 14 15 l5_10 l10_13 l13_14 l14_15
private lemma o579 (g:Ctx):T g 6 9 11→T g 9 11 12→T g 11 12 13→False:=k5 g 6 9 11 12 13 l6_9 l9_11 l11_12 l12_13
private lemma o580 (g:Ctx):T g 7 8 12→T g 8 12 13→T g 12 13 15→False:=k5 g 7 8 12 13 15 l7_8 l8_12 l12_13 l13_15
private lemma o581 (g:Ctx):T g 7 10 11→T g 10 11 12→T g 11 12 13→False:=k5 g 7 10 11 12 13 l7_10 l10_11 l11_12 l12_13
private lemma o582 (g:Ctx):T g 7 10 11→T g 10 11 14→T g 11 14 15→False:=k5 g 7 10 11 14 15 l7_10 l10_11 l11_14 l14_15
private lemma o583 (g:Ctx):T g 7 11 12→T g 11 12 13→T g 12 13 15→False:=k5 g 7 11 12 13 15 l7_11 l11_12 l12_13 l13_15
private lemma o584 (g:Ctx):T g 7 11 12→T g 11 12 14→T g 12 14 15→False:=k5 g 7 11 12 14 15 l7_11 l11_12 l12_14 l14_15
private lemma o585 (g:Ctx):T g 8 9 10→T g 9 10 11→T g 10 11 12→False:=k5 g 8 9 10 11 12 l8_9 l9_10 l10_11 l11_12
private lemma o586 (g:Ctx):T g 8 9 10→T g 9 10 11→T g 10 11 13→False:=k5 g 8 9 10 11 13 l8_9 l9_10 l10_11 l11_13
private lemma o587 (g:Ctx):T g 8 9 10→T g 9 10 11→T g 10 11 14→False:=k5 g 8 9 10 11 14 l8_9 l9_10 l10_11 l11_14
private lemma o588 (g:Ctx):T g 8 9 10→T g 9 10 12→T g 10 12 13→False:=k5 g 8 9 10 12 13 l8_9 l9_10 l10_12 l12_13
private lemma o589 (g:Ctx):T g 8 9 10→T g 9 10 14→T g 10 14 15→False:=k5 g 8 9 10 14 15 l8_9 l9_10 l10_14 l14_15
private lemma o590 (g:Ctx):T g 8 10 11→T g 10 11 12→T g 11 12 13→False:=k5 g 8 10 11 12 13 l8_10 l10_11 l11_12 l12_13
private lemma o591 (g:Ctx):T g 8 10 11→T g 10 11 14→T g 11 14 15→False:=k5 g 8 10 11 14 15 l8_10 l10_11 l11_14 l14_15
private lemma o592 (g:Ctx):T g 8 10 12→T g 10 12 13→T g 12 13 15→False:=k5 g 8 10 12 13 15 l8_10 l10_12 l12_13 l13_15
private lemma o593 (g:Ctx):T g 8 10 12→T g 10 12 14→T g 12 14 15→False:=k5 g 8 10 12 14 15 l8_10 l10_12 l12_14 l14_15
private lemma o594 (g:Ctx):T g 8 10 13→T g 10 13 14→T g 13 14 15→False:=k5 g 8 10 13 14 15 l8_10 l10_13 l13_14 l14_15
private lemma o595 (g:Ctx):T g 8 11 12→T g 11 12 13→T g 12 13 15→False:=k5 g 8 11 12 13 15 l8_11 l11_12 l12_13 l13_15
private lemma o596 (g:Ctx):T g 8 11 12→T g 11 12 14→T g 12 14 15→False:=k5 g 8 11 12 14 15 l8_11 l11_12 l12_14 l14_15
private lemma o597 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 6→False:=k6 g 0 1 2 3 4 6 l0_1 l1_2 l2_3 l3_4 l4_6
private lemma o598 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 9→False:=k6 g 0 1 2 3 4 9 l0_1 l1_2 l2_3 l3_4 l4_9
private lemma o599 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 12→False:=k6 g 0 1 2 3 4 12 l0_1 l1_2 l2_3 l3_4 l4_12
private lemma o600 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 14→False:=k6 g 0 1 2 3 4 14 l0_1 l1_2 l2_3 l3_4 l4_14
private lemma o601 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 15→False:=k6 g 0 1 2 3 4 15 l0_1 l1_2 l2_3 l3_4 l4_15
private lemma o602 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 5→F g 3 5 6→False:=k6 g 0 1 2 3 5 6 l0_1 l1_2 l2_3 l3_5 l5_6
private lemma o603 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 6→F g 3 6 9→False:=k6 g 0 1 2 3 6 9 l0_1 l1_2 l2_3 l3_6 l6_9
private lemma o604 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 6→F g 3 6 14→False:=k6 g 0 1 2 3 6 14 l0_1 l1_2 l2_3 l3_6 l6_14
private lemma o605 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 10→False:=k6 g 0 1 2 3 9 10 l0_1 l1_2 l2_3 l3_9 l9_10
private lemma o606 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 12→False:=k6 g 0 1 2 3 9 12 l0_1 l1_2 l2_3 l3_9 l9_12
private lemma o607 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 14→False:=k6 g 0 1 2 3 9 14 l0_1 l1_2 l2_3 l3_9 l9_14
private lemma o608 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 15→False:=k6 g 0 1 2 3 9 15 l0_1 l1_2 l2_3 l3_9 l9_15
private lemma o609 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 10→F g 3 10 14→False:=k6 g 0 1 2 3 10 14 l0_1 l1_2 l2_3 l3_10 l10_14
private lemma o610 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 12→F g 3 12 14→False:=k6 g 0 1 2 3 12 14 l0_1 l1_2 l2_3 l3_12 l12_14
private lemma o611 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 14→F g 3 14 15→False:=k6 g 0 1 2 3 14 15 l0_1 l1_2 l2_3 l3_14 l14_15
private lemma o612 (g:Ctx):F g 0 1 2→F g 1 2 4→F g 2 4 5→F g 4 5 6→False:=k6 g 0 1 2 4 5 6 l0_1 l1_2 l2_4 l4_5 l5_6
private lemma o613 (g:Ctx):F g 0 1 2→F g 1 2 4→F g 2 4 5→F g 4 5 9→False:=k6 g 0 1 2 4 5 9 l0_1 l1_2 l2_4 l4_5 l5_9
private lemma o614 (g:Ctx):F g 0 1 2→F g 1 2 4→F g 2 4 6→F g 4 6 9→False:=k6 g 0 1 2 4 6 9 l0_1 l1_2 l2_4 l4_6 l6_9
private lemma o615 (g:Ctx):F g 0 1 2→F g 1 2 4→F g 2 4 6→F g 4 6 11→False:=k6 g 0 1 2 4 6 11 l0_1 l1_2 l2_4 l4_6 l6_11
private lemma o616 (g:Ctx):F g 0 1 2→F g 1 2 4→F g 2 4 9→F g 4 9 10→False:=k6 g 0 1 2 4 9 10 l0_1 l1_2 l2_4 l4_9 l9_10
private lemma o617 (g:Ctx):F g 0 1 2→F g 1 2 6→F g 2 6 9→F g 6 9 10→False:=k6 g 0 1 2 6 9 10 l0_1 l1_2 l2_6 l6_9 l9_10
private lemma o618 (g:Ctx):F g 0 1 2→F g 1 2 6→F g 2 6 9→F g 6 9 14→False:=k6 g 0 1 2 6 9 14 l0_1 l1_2 l2_6 l6_9 l9_14
private lemma o619 (g:Ctx):F g 0 1 3→F g 1 3 4→F g 3 4 6→F g 4 6 9→False:=k6 g 0 1 3 4 6 9 l0_1 l1_3 l3_4 l4_6 l6_9
private lemma o620 (g:Ctx):F g 0 1 3→F g 1 3 4→F g 3 4 14→F g 4 14 15→False:=k6 g 0 1 3 4 14 15 l0_1 l1_3 l3_4 l4_14 l14_15
private lemma o621 (g:Ctx):F g 0 1 3→F g 1 3 6→F g 3 6 9→F g 6 9 10→False:=k6 g 0 1 3 6 9 10 l0_1 l1_3 l3_6 l6_9 l9_10
private lemma o622 (g:Ctx):F g 0 1 3→F g 1 3 6→F g 3 6 9→F g 6 9 14→False:=k6 g 0 1 3 6 9 14 l0_1 l1_3 l3_6 l6_9 l9_14
private lemma o623 (g:Ctx):F g 0 1 3→F g 1 3 6→F g 3 6 9→F g 6 9 15→False:=k6 g 0 1 3 6 9 15 l0_1 l1_3 l3_6 l6_9 l9_15
private lemma o624 (g:Ctx):F g 0 1 3→F g 1 3 6→F g 3 6 11→F g 6 11 12→False:=k6 g 0 1 3 6 11 12 l0_1 l1_3 l3_6 l6_11 l11_12
private lemma o625 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 11→F g 9 11 12→False:=k6 g 0 1 3 9 11 12 l0_1 l1_3 l3_9 l9_11 l11_12
private lemma o626 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 12→F g 9 12 13→False:=k6 g 0 1 3 9 12 13 l0_1 l1_3 l3_9 l9_12 l12_13
private lemma o627 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 14→F g 9 14 15→False:=k6 g 0 1 3 9 14 15 l0_1 l1_3 l3_9 l9_14 l14_15
private lemma o628 (g:Ctx):F g 0 1 3→F g 1 3 10→F g 3 10 14→F g 10 14 15→False:=k6 g 0 1 3 10 14 15 l0_1 l1_3 l3_10 l10_14 l14_15
private lemma o629 (g:Ctx):F g 0 1 3→F g 1 3 12→F g 3 12 13→F g 12 13 14→False:=k6 g 0 1 3 12 13 14 l0_1 l1_3 l3_12 l12_13 l13_14
private lemma o630 (g:Ctx):F g 0 1 3→F g 1 3 12→F g 3 12 14→F g 12 14 15→False:=k6 g 0 1 3 12 14 15 l0_1 l1_3 l3_12 l12_14 l14_15
private lemma o631 (g:Ctx):F g 0 1 4→F g 1 4 6→F g 4 6 9→F g 6 9 10→False:=k6 g 0 1 4 6 9 10 l0_1 l1_4 l4_6 l6_9 l9_10
private lemma o632 (g:Ctx):F g 0 1 4→F g 1 4 6→F g 4 6 9→F g 6 9 14→False:=k6 g 0 1 4 6 9 14 l0_1 l1_4 l4_6 l6_9 l9_14
private lemma o633 (g:Ctx):F g 0 1 4→F g 1 4 6→F g 4 6 11→F g 6 11 12→False:=k6 g 0 1 4 6 11 12 l0_1 l1_4 l4_6 l6_11 l11_12
private lemma o634 (g:Ctx):F g 0 1 4→F g 1 4 9→F g 4 9 11→F g 9 11 12→False:=k6 g 0 1 4 9 11 12 l0_1 l1_4 l4_9 l9_11 l11_12
private lemma o635 (g:Ctx):F g 0 1 4→F g 1 4 10→F g 4 10 11→F g 10 11 12→False:=k6 g 0 1 4 10 11 12 l0_1 l1_4 l4_10 l10_11 l11_12
private lemma o636 (g:Ctx):F g 0 1 4→F g 1 4 10→F g 4 10 14→F g 10 14 15→False:=k6 g 0 1 4 10 14 15 l0_1 l1_4 l4_10 l10_14 l14_15
private lemma o637 (g:Ctx):F g 0 1 4→F g 1 4 12→F g 4 12 13→F g 12 13 14→False:=k6 g 0 1 4 12 13 14 l0_1 l1_4 l4_12 l12_13 l13_14
private lemma o638 (g:Ctx):F g 0 1 6→F g 1 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 0 1 6 7 8 9 l0_1 l1_6 l6_7 l7_8 l8_9
private lemma o639 (g:Ctx):F g 0 1 6→F g 1 6 9→F g 6 9 10→F g 9 10 14→False:=k6 g 0 1 6 9 10 14 l0_1 l1_6 l6_9 l9_10 l10_14
private lemma o640 (g:Ctx):F g 0 1 6→F g 1 6 9→F g 6 9 14→F g 9 14 15→False:=k6 g 0 1 6 9 14 15 l0_1 l1_6 l6_9 l9_14 l14_15
private lemma o641 (g:Ctx):F g 0 1 6→F g 1 6 10→F g 6 10 11→F g 10 11 12→False:=k6 g 0 1 6 10 11 12 l0_1 l1_6 l6_10 l10_11 l11_12
private lemma o642 (g:Ctx):F g 0 1 6→F g 1 6 10→F g 6 10 14→F g 10 14 15→False:=k6 g 0 1 6 10 14 15 l0_1 l1_6 l6_10 l10_14 l14_15
private lemma o643 (g:Ctx):F g 0 1 9→F g 1 9 10→F g 9 10 11→F g 10 11 12→False:=k6 g 0 1 9 10 11 12 l0_1 l1_9 l9_10 l10_11 l11_12
private lemma o644 (g:Ctx):F g 0 1 9→F g 1 9 11→F g 9 11 12→F g 11 12 13→False:=k6 g 0 1 9 11 12 13 l0_1 l1_9 l9_11 l11_12 l12_13
private lemma o645 (g:Ctx):F g 0 1 9→F g 1 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 0 1 9 11 13 14 l0_1 l1_9 l9_11 l11_13 l13_14
private lemma o646 (g:Ctx):F g 0 1 9→F g 1 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 0 1 9 12 13 14 l0_1 l1_9 l9_12 l12_13 l13_14
private lemma o647 (g:Ctx):F g 0 1 10→F g 1 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 0 1 10 11 13 14 l0_1 l1_10 l10_11 l11_13 l13_14
private lemma o648 (g:Ctx):F g 0 1 10→F g 1 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 0 1 10 12 13 14 l0_1 l1_10 l10_12 l12_13 l13_14
private lemma o649 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 5→F g 4 5 6→False:=k6 g 0 2 3 4 5 6 l0_2 l2_3 l3_4 l4_5 l5_6
private lemma o650 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 6→F g 4 6 9→False:=k6 g 0 2 3 4 6 9 l0_2 l2_3 l3_4 l4_6 l6_9
private lemma o651 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 6→F g 4 6 15→False:=k6 g 0 2 3 4 6 15 l0_2 l2_3 l3_4 l4_6 l6_15
private lemma o652 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 7→F g 4 7 10→False:=k6 g 0 2 3 4 7 10 l0_2 l2_3 l3_4 l4_7 l7_10
private lemma o653 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 14→False:=k6 g 0 2 3 4 9 14 l0_2 l2_3 l3_4 l4_9 l9_14
private lemma o654 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 10→F g 4 10 14→False:=k6 g 0 2 3 4 10 14 l0_2 l2_3 l3_4 l4_10 l10_14
private lemma o655 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 14→F g 4 14 15→False:=k6 g 0 2 3 4 14 15 l0_2 l2_3 l3_4 l4_14 l14_15
private lemma o656 (g:Ctx):F g 0 2 3→F g 2 3 6→F g 3 6 9→F g 6 9 10→False:=k6 g 0 2 3 6 9 10 l0_2 l2_3 l3_6 l6_9 l9_10
private lemma o657 (g:Ctx):F g 0 2 3→F g 2 3 6→F g 3 6 9→F g 6 9 14→False:=k6 g 0 2 3 6 9 14 l0_2 l2_3 l3_6 l6_9 l9_14
private lemma o658 (g:Ctx):F g 0 2 3→F g 2 3 6→F g 3 6 10→F g 6 10 14→False:=k6 g 0 2 3 6 10 14 l0_2 l2_3 l3_6 l6_10 l10_14
private lemma o659 (g:Ctx):F g 0 2 3→F g 2 3 6→F g 3 6 14→F g 6 14 15→False:=k6 g 0 2 3 6 14 15 l0_2 l2_3 l3_6 l6_14 l14_15
private lemma o660 (g:Ctx):F g 0 2 4→F g 2 4 5→F g 4 5 6→F g 5 6 15→False:=k6 g 0 2 4 5 6 15 l0_2 l2_4 l4_5 l5_6 l6_15
private lemma o661 (g:Ctx):F g 0 2 4→F g 2 4 5→F g 4 5 7→F g 5 7 11→False:=k6 g 0 2 4 5 7 11 l0_2 l2_4 l4_5 l5_7 l7_11
private lemma o662 (g:Ctx):F g 0 2 4→F g 2 4 5→F g 4 5 8→F g 5 8 11→False:=k6 g 0 2 4 5 8 11 l0_2 l2_4 l4_5 l5_8 l8_11
private lemma o663 (g:Ctx):F g 0 2 4→F g 2 4 6→F g 4 6 9→F g 6 9 14→False:=k6 g 0 2 4 6 9 14 l0_2 l2_4 l4_6 l6_9 l9_14
private lemma o664 (g:Ctx):F g 0 2 4→F g 2 4 6→F g 4 6 9→F g 6 9 15→False:=k6 g 0 2 4 6 9 15 l0_2 l2_4 l4_6 l6_9 l9_15
private lemma o665 (g:Ctx):F g 0 2 6→F g 2 6 9→F g 6 9 10→F g 9 10 14→False:=k6 g 0 2 6 9 10 14 l0_2 l2_6 l6_9 l9_10 l10_14
private lemma o666 (g:Ctx):F g 0 2 6→F g 2 6 9→F g 6 9 14→F g 9 14 15→False:=k6 g 0 2 6 9 14 15 l0_2 l2_6 l6_9 l9_14 l14_15
private lemma o667 (g:Ctx):F g 0 2 6→F g 2 6 10→F g 6 10 11→F g 10 11 12→False:=k6 g 0 2 6 10 11 12 l0_2 l2_6 l6_10 l10_11 l11_12
private lemma o668 (g:Ctx):F g 0 3 4→F g 3 4 6→F g 4 6 9→F g 6 9 10→False:=k6 g 0 3 4 6 9 10 l0_3 l3_4 l4_6 l6_9 l9_10
private lemma o669 (g:Ctx):F g 0 3 4→F g 3 4 6→F g 4 6 9→F g 6 9 14→False:=k6 g 0 3 4 6 9 14 l0_3 l3_4 l4_6 l6_9 l9_14
private lemma o670 (g:Ctx):F g 0 3 4→F g 3 4 6→F g 4 6 9→F g 6 9 15→False:=k6 g 0 3 4 6 9 15 l0_3 l3_4 l4_6 l6_9 l9_15
private lemma o671 (g:Ctx):F g 0 3 4→F g 3 4 9→F g 4 9 10→F g 9 10 14→False:=k6 g 0 3 4 9 10 14 l0_3 l3_4 l4_9 l9_10 l10_14
private lemma o672 (g:Ctx):F g 0 3 4→F g 3 4 9→F g 4 9 10→F g 9 10 15→False:=k6 g 0 3 4 9 10 15 l0_3 l3_4 l4_9 l9_10 l10_15
private lemma o673 (g:Ctx):F g 0 3 4→F g 3 4 9→F g 4 9 14→F g 9 14 15→False:=k6 g 0 3 4 9 14 15 l0_3 l3_4 l4_9 l9_14 l14_15
private lemma o674 (g:Ctx):F g 0 3 4→F g 3 4 10→F g 4 10 11→F g 10 11 12→False:=k6 g 0 3 4 10 11 12 l0_3 l3_4 l4_10 l10_11 l11_12
private lemma o675 (g:Ctx):F g 0 3 4→F g 3 4 12→F g 4 12 13→F g 12 13 14→False:=k6 g 0 3 4 12 13 14 l0_3 l3_4 l4_12 l12_13 l13_14
private lemma o676 (g:Ctx):F g 0 3 6→F g 3 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 0 3 6 7 8 9 l0_3 l3_6 l6_7 l7_8 l8_9
private lemma o677 (g:Ctx):F g 0 3 6→F g 3 6 9→F g 6 9 10→F g 9 10 14→False:=k6 g 0 3 6 9 10 14 l0_3 l3_6 l6_9 l9_10 l10_14
private lemma o678 (g:Ctx):F g 0 3 6→F g 3 6 9→F g 6 9 10→F g 9 10 15→False:=k6 g 0 3 6 9 10 15 l0_3 l3_6 l6_9 l9_10 l10_15
private lemma o679 (g:Ctx):F g 0 3 6→F g 3 6 9→F g 6 9 14→F g 9 14 15→False:=k6 g 0 3 6 9 14 15 l0_3 l3_6 l6_9 l9_14 l14_15
private lemma o680 (g:Ctx):F g 0 3 6→F g 3 6 10→F g 6 10 11→F g 10 11 12→False:=k6 g 0 3 6 10 11 12 l0_3 l3_6 l6_10 l10_11 l11_12
private lemma o681 (g:Ctx):F g 0 3 6→F g 3 6 10→F g 6 10 14→F g 10 14 15→False:=k6 g 0 3 6 10 14 15 l0_3 l3_6 l6_10 l10_14 l14_15
private lemma o682 (g:Ctx):F g 0 3 9→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 0 3 9 11 13 14 l0_3 l3_9 l9_11 l11_13 l13_14
private lemma o683 (g:Ctx):F g 0 3 9→F g 3 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 0 3 9 12 13 14 l0_3 l3_9 l9_12 l12_13 l13_14
private lemma o684 (g:Ctx):F g 0 3 10→F g 3 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 0 3 10 12 13 14 l0_3 l3_10 l10_12 l12_13 l13_14
private lemma o685 (g:Ctx):F g 0 4 6→F g 4 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 0 4 6 7 8 9 l0_4 l4_6 l6_7 l7_8 l8_9
private lemma o686 (g:Ctx):F g 0 4 6→F g 4 6 9→F g 6 9 10→F g 9 10 14→False:=k6 g 0 4 6 9 10 14 l0_4 l4_6 l6_9 l9_10 l10_14
private lemma o687 (g:Ctx):F g 0 4 6→F g 4 6 9→F g 6 9 10→F g 9 10 15→False:=k6 g 0 4 6 9 10 15 l0_4 l4_6 l6_9 l9_10 l10_15
private lemma o688 (g:Ctx):F g 0 4 6→F g 4 6 9→F g 6 9 14→F g 9 14 15→False:=k6 g 0 4 6 9 14 15 l0_4 l4_6 l6_9 l9_14 l14_15
private lemma o689 (g:Ctx):F g 0 4 6→F g 4 6 10→F g 6 10 14→F g 10 14 15→False:=k6 g 0 4 6 10 14 15 l0_4 l4_6 l6_10 l10_14 l14_15
private lemma o690 (g:Ctx):F g 0 4 9→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 0 4 9 11 13 14 l0_4 l4_9 l9_11 l11_13 l13_14
private lemma o691 (g:Ctx):F g 0 4 9→F g 4 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 0 4 9 12 13 14 l0_4 l4_9 l9_12 l12_13 l13_14
private lemma o692 (g:Ctx):F g 0 4 10→F g 4 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 0 4 10 11 13 14 l0_4 l4_10 l10_11 l11_13 l13_14
private lemma o693 (g:Ctx):F g 0 9 10→F g 9 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 0 9 10 11 13 14 l0_9 l9_10 l10_11 l11_13 l13_14
private lemma o694 (g:Ctx):F g 0 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 0 9 11 12 13 14 l0_9 l9_11 l11_12 l12_13 l13_14
private lemma o695 (g:Ctx):F g 0 9 11→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 0 9 11 13 14 15 l0_9 l9_11 l11_13 l13_14 l14_15
private lemma o696 (g:Ctx):F g 0 9 12→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 0 9 12 13 14 15 l0_9 l9_12 l12_13 l13_14 l14_15
private lemma o697 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 5→F g 4 5 6→False:=k6 g 1 2 3 4 5 6 l1_2 l2_3 l3_4 l4_5 l5_6
private lemma o698 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 6→F g 4 6 9→False:=k6 g 1 2 3 4 6 9 l1_2 l2_3 l3_4 l4_6 l6_9
private lemma o699 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 6→F g 4 6 10→False:=k6 g 1 2 3 4 6 10 l1_2 l2_3 l3_4 l4_6 l6_10
private lemma o700 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 6→F g 4 6 12→False:=k6 g 1 2 3 4 6 12 l1_2 l2_3 l3_4 l4_6 l6_12
private lemma o701 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 6→F g 4 6 14→False:=k6 g 1 2 3 4 6 14 l1_2 l2_3 l3_4 l4_6 l6_14
private lemma o702 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 6→F g 4 6 15→False:=k6 g 1 2 3 4 6 15 l1_2 l2_3 l3_4 l4_6 l6_15
private lemma o703 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 7→F g 4 7 9→False:=k6 g 1 2 3 4 7 9 l1_2 l2_3 l3_4 l4_7 l7_9
private lemma o704 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 8→F g 4 8 9→False:=k6 g 1 2 3 4 8 9 l1_2 l2_3 l3_4 l4_8 l8_9
private lemma o705 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 8→F g 4 8 11→False:=k6 g 1 2 3 4 8 11 l1_2 l2_3 l3_4 l4_8 l8_11
private lemma o706 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 10→False:=k6 g 1 2 3 4 9 10 l1_2 l2_3 l3_4 l4_9 l9_10
private lemma o707 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 11→False:=k6 g 1 2 3 4 9 11 l1_2 l2_3 l3_4 l4_9 l9_11
private lemma o708 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 12→False:=k6 g 1 2 3 4 9 12 l1_2 l2_3 l3_4 l4_9 l9_12
private lemma o709 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 14→False:=k6 g 1 2 3 4 9 14 l1_2 l2_3 l3_4 l4_9 l9_14
private lemma o710 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 15→False:=k6 g 1 2 3 4 9 15 l1_2 l2_3 l3_4 l4_9 l9_15
private lemma o711 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 10→F g 4 10 14→False:=k6 g 1 2 3 4 10 14 l1_2 l2_3 l3_4 l4_10 l10_14
private lemma o712 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 11→F g 4 11 12→False:=k6 g 1 2 3 4 11 12 l1_2 l2_3 l3_4 l4_11 l11_12
private lemma o713 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 12→F g 4 12 13→False:=k6 g 1 2 3 4 12 13 l1_2 l2_3 l3_4 l4_12 l12_13
private lemma o714 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 12→F g 4 12 14→False:=k6 g 1 2 3 4 12 14 l1_2 l2_3 l3_4 l4_12 l12_14
private lemma o715 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 14→F g 4 14 15→False:=k6 g 1 2 3 4 14 15 l1_2 l2_3 l3_4 l4_14 l14_15
private lemma o716 (g:Ctx):F g 1 2 3→F g 2 3 5→F g 3 5 6→F g 5 6 10→False:=k6 g 1 2 3 5 6 10 l1_2 l2_3 l3_5 l5_6 l6_10
private lemma o717 (g:Ctx):F g 1 2 3→F g 2 3 5→F g 3 5 7→F g 5 7 9→False:=k6 g 1 2 3 5 7 9 l1_2 l2_3 l3_5 l5_7 l7_9
private lemma o718 (g:Ctx):F g 1 2 3→F g 2 3 5→F g 3 5 9→F g 5 9 10→False:=k6 g 1 2 3 5 9 10 l1_2 l2_3 l3_5 l5_9 l9_10
private lemma o719 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 9→F g 6 9 10→False:=k6 g 1 2 3 6 9 10 l1_2 l2_3 l3_6 l6_9 l9_10
private lemma o720 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 9→F g 6 9 13→False:=k6 g 1 2 3 6 9 13 l1_2 l2_3 l3_6 l6_9 l9_13
private lemma o721 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 9→F g 6 9 14→False:=k6 g 1 2 3 6 9 14 l1_2 l2_3 l3_6 l6_9 l9_14
private lemma o722 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 9→F g 6 9 15→False:=k6 g 1 2 3 6 9 15 l1_2 l2_3 l3_6 l6_9 l9_15
private lemma o723 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 10→F g 6 10 14→False:=k6 g 1 2 3 6 10 14 l1_2 l2_3 l3_6 l6_10 l10_14
private lemma o724 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 11→F g 6 11 12→False:=k6 g 1 2 3 6 11 12 l1_2 l2_3 l3_6 l6_11 l11_12
private lemma o725 (g:Ctx):F g 1 2 3→F g 2 3 7→F g 3 7 8→F g 7 8 9→False:=k6 g 1 2 3 7 8 9 l1_2 l2_3 l3_7 l7_8 l8_9
private lemma o726 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 12→F g 9 12 13→False:=k6 g 1 2 3 9 12 13 l1_2 l2_3 l3_9 l9_12 l12_13
private lemma o727 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 14→F g 9 14 15→False:=k6 g 1 2 3 9 14 15 l1_2 l2_3 l3_9 l9_14 l14_15
private lemma o728 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 9→F g 6 9 10→False:=k6 g 1 2 4 6 9 10 l1_2 l2_4 l4_6 l6_9 l9_10
private lemma o729 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 9→F g 6 9 14→False:=k6 g 1 2 4 6 9 14 l1_2 l2_4 l4_6 l6_9 l9_14
private lemma o730 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 9→F g 6 9 15→False:=k6 g 1 2 4 6 9 15 l1_2 l2_4 l4_6 l6_9 l9_15
private lemma o731 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 11→F g 6 11 12→False:=k6 g 1 2 4 6 11 12 l1_2 l2_4 l4_6 l6_11 l11_12
private lemma o732 (g:Ctx):F g 1 2 4→F g 2 4 9→F g 4 9 10→F g 9 10 14→False:=k6 g 1 2 4 9 10 14 l1_2 l2_4 l4_9 l9_10 l10_14
private lemma o733 (g:Ctx):F g 1 2 4→F g 2 4 9→F g 4 9 14→F g 9 14 15→False:=k6 g 1 2 4 9 14 15 l1_2 l2_4 l4_9 l9_14 l14_15
private lemma o734 (g:Ctx):F g 1 2 4→F g 2 4 10→F g 4 10 11→F g 10 11 12→False:=k6 g 1 2 4 10 11 12 l1_2 l2_4 l4_10 l10_11 l11_12
private lemma o735 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 10→F g 6 10 14→False:=k6 g 1 2 5 6 10 14 l1_2 l2_5 l5_6 l6_10 l10_14
private lemma o736 (g:Ctx):F g 1 2 5→F g 2 5 7→F g 5 7 8→F g 7 8 9→False:=k6 g 1 2 5 7 8 9 l1_2 l2_5 l5_7 l7_8 l8_9
private lemma o737 (g:Ctx):F g 1 2 5→F g 2 5 7→F g 5 7 11→F g 7 11 12→False:=k6 g 1 2 5 7 11 12 l1_2 l2_5 l5_7 l7_11 l11_12
private lemma o738 (g:Ctx):F g 1 2 5→F g 2 5 7→F g 5 7 11→F g 7 11 13→False:=k6 g 1 2 5 7 11 13 l1_2 l2_5 l5_7 l7_11 l11_13
private lemma o739 (g:Ctx):F g 1 2 6→F g 2 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 1 2 6 7 8 9 l1_2 l2_6 l6_7 l7_8 l8_9
private lemma o740 (g:Ctx):F g 1 2 6→F g 2 6 9→F g 6 9 10→F g 9 10 14→False:=k6 g 1 2 6 9 10 14 l1_2 l2_6 l6_9 l9_10 l10_14
private lemma o741 (g:Ctx):F g 1 2 6→F g 2 6 10→F g 6 10 11→F g 10 11 12→False:=k6 g 1 2 6 10 11 12 l1_2 l2_6 l6_10 l10_11 l11_12
private lemma o742 (g:Ctx):F g 1 2 7→F g 2 7 8→F g 7 8 10→F g 8 10 11→False:=k6 g 1 2 7 8 10 11 l1_2 l2_7 l7_8 l8_10 l10_11
private lemma o743 (g:Ctx):F g 1 2 9→F g 2 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 1 2 9 11 13 14 l1_2 l2_9 l9_11 l11_13 l13_14
private lemma o744 (g:Ctx):F g 1 3 4→F g 3 4 6→F g 4 6 9→F g 6 9 10→False:=k6 g 1 3 4 6 9 10 l1_3 l3_4 l4_6 l6_9 l9_10
private lemma o745 (g:Ctx):F g 1 3 4→F g 3 4 6→F g 4 6 9→F g 6 9 14→False:=k6 g 1 3 4 6 9 14 l1_3 l3_4 l4_6 l6_9 l9_14
private lemma o746 (g:Ctx):F g 1 3 4→F g 3 4 6→F g 4 6 9→F g 6 9 15→False:=k6 g 1 3 4 6 9 15 l1_3 l3_4 l4_6 l6_9 l9_15
private lemma o747 (g:Ctx):F g 1 3 4→F g 3 4 6→F g 4 6 11→F g 6 11 12→False:=k6 g 1 3 4 6 11 12 l1_3 l3_4 l4_6 l6_11 l11_12
private lemma o748 (g:Ctx):F g 1 3 4→F g 3 4 9→F g 4 9 14→F g 9 14 15→False:=k6 g 1 3 4 9 14 15 l1_3 l3_4 l4_9 l9_14 l14_15
private lemma o749 (g:Ctx):F g 1 3 4→F g 3 4 10→F g 4 10 11→F g 10 11 12→False:=k6 g 1 3 4 10 11 12 l1_3 l3_4 l4_10 l10_11 l11_12
private lemma o750 (g:Ctx):F g 1 3 6→F g 3 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 1 3 6 7 8 9 l1_3 l3_6 l6_7 l7_8 l8_9
private lemma o751 (g:Ctx):F g 1 3 6→F g 3 6 9→F g 6 9 10→F g 9 10 14→False:=k6 g 1 3 6 9 10 14 l1_3 l3_6 l6_9 l9_10 l10_14
private lemma o752 (g:Ctx):F g 1 3 6→F g 3 6 9→F g 6 9 14→F g 9 14 15→False:=k6 g 1 3 6 9 14 15 l1_3 l3_6 l6_9 l9_14 l14_15
private lemma o753 (g:Ctx):F g 1 3 6→F g 3 6 10→F g 6 10 11→F g 10 11 12→False:=k6 g 1 3 6 10 11 12 l1_3 l3_6 l6_10 l10_11 l11_12
private lemma o754 (g:Ctx):F g 1 3 6→F g 3 6 10→F g 6 10 14→F g 10 14 15→False:=k6 g 1 3 6 10 14 15 l1_3 l3_6 l6_10 l10_14 l14_15
private lemma o755 (g:Ctx):F g 1 3 6→F g 3 6 11→F g 6 11 12→F g 11 12 14→False:=k6 g 1 3 6 11 12 14 l1_3 l3_6 l6_11 l11_12 l12_14
private lemma o756 (g:Ctx):F g 1 3 6→F g 3 6 11→F g 6 11 13→F g 11 13 14→False:=k6 g 1 3 6 11 13 14 l1_3 l3_6 l6_11 l11_13 l13_14
private lemma o757 (g:Ctx):F g 1 3 9→F g 3 9 10→F g 9 10 11→F g 10 11 12→False:=k6 g 1 3 9 10 11 12 l1_3 l3_9 l9_10 l10_11 l11_12
private lemma o758 (g:Ctx):F g 1 3 9→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 1 3 9 11 13 14 l1_3 l3_9 l9_11 l11_13 l13_14
private lemma o759 (g:Ctx):F g 1 3 9→F g 3 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 1 3 9 12 13 14 l1_3 l3_9 l9_12 l12_13 l13_14
private lemma o760 (g:Ctx):F g 1 3 10→F g 3 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 1 3 10 11 13 14 l1_3 l3_10 l10_11 l11_13 l13_14
private lemma o761 (g:Ctx):F g 1 3 10→F g 3 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 1 3 10 12 13 14 l1_3 l3_10 l10_12 l12_13 l13_14
private lemma o762 (g:Ctx):F g 1 4 5→F g 4 5 7→F g 5 7 10→F g 7 10 14→False:=k6 g 1 4 5 7 10 14 l1_4 l4_5 l5_7 l7_10 l10_14
private lemma o763 (g:Ctx):F g 1 4 6→F g 4 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 1 4 6 7 8 9 l1_4 l4_6 l6_7 l7_8 l8_9
private lemma o764 (g:Ctx):F g 1 4 6→F g 4 6 9→F g 6 9 10→F g 9 10 14→False:=k6 g 1 4 6 9 10 14 l1_4 l4_6 l6_9 l9_10 l10_14
private lemma o765 (g:Ctx):F g 1 4 6→F g 4 6 9→F g 6 9 10→F g 9 10 15→False:=k6 g 1 4 6 9 10 15 l1_4 l4_6 l6_9 l9_10 l10_15
private lemma o766 (g:Ctx):F g 1 4 6→F g 4 6 9→F g 6 9 13→F g 9 13 14→False:=k6 g 1 4 6 9 13 14 l1_4 l4_6 l6_9 l9_13 l13_14
private lemma o767 (g:Ctx):F g 1 4 6→F g 4 6 9→F g 6 9 14→F g 9 14 15→False:=k6 g 1 4 6 9 14 15 l1_4 l4_6 l6_9 l9_14 l14_15
private lemma o768 (g:Ctx):F g 1 4 6→F g 4 6 10→F g 6 10 11→F g 10 11 12→False:=k6 g 1 4 6 10 11 12 l1_4 l4_6 l6_10 l10_11 l11_12
private lemma o769 (g:Ctx):F g 1 4 6→F g 4 6 10→F g 6 10 14→F g 10 14 15→False:=k6 g 1 4 6 10 14 15 l1_4 l4_6 l6_10 l10_14 l14_15
private lemma o770 (g:Ctx):F g 1 4 6→F g 4 6 11→F g 6 11 12→F g 11 12 14→False:=k6 g 1 4 6 11 12 14 l1_4 l4_6 l6_11 l11_12 l12_14
private lemma o771 (g:Ctx):F g 1 4 6→F g 4 6 11→F g 6 11 13→F g 11 13 14→False:=k6 g 1 4 6 11 13 14 l1_4 l4_6 l6_11 l11_13 l13_14
private lemma o772 (g:Ctx):F g 1 4 7→F g 4 7 10→F g 7 10 11→F g 10 11 14→False:=k6 g 1 4 7 10 11 14 l1_4 l4_7 l7_10 l10_11 l11_14
private lemma o773 (g:Ctx):F g 1 4 7→F g 4 7 10→F g 7 10 12→F g 10 12 14→False:=k6 g 1 4 7 10 12 14 l1_4 l4_7 l7_10 l10_12 l12_14
private lemma o774 (g:Ctx):F g 1 4 9→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 1 4 9 11 13 14 l1_4 l4_9 l9_11 l11_13 l13_14
private lemma o775 (g:Ctx):F g 1 4 9→F g 4 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 1 4 9 12 13 14 l1_4 l4_9 l9_12 l12_13 l13_14
private lemma o776 (g:Ctx):F g 1 4 10→F g 4 10 11→F g 10 11 12→F g 11 12 14→False:=k6 g 1 4 10 11 12 14 l1_4 l4_10 l10_11 l11_12 l12_14
private lemma o777 (g:Ctx):F g 1 4 10→F g 4 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 1 4 10 11 13 14 l1_4 l4_10 l10_11 l11_13 l13_14
private lemma o778 (g:Ctx):F g 1 6 7→F g 6 7 11→F g 7 11 13→F g 11 13 14→False:=k6 g 1 6 7 11 13 14 l1_6 l6_7 l7_11 l11_13 l13_14
private lemma o779 (g:Ctx):F g 1 6 9→F g 6 9 10→F g 9 10 14→F g 10 14 15→False:=k6 g 1 6 9 10 14 15 l1_6 l6_9 l9_10 l10_14 l14_15
private lemma o780 (g:Ctx):F g 1 9 10→F g 9 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 1 9 10 11 13 14 l1_9 l9_10 l10_11 l11_13 l13_14
private lemma o781 (g:Ctx):F g 1 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 1 9 11 12 13 14 l1_9 l9_11 l11_12 l12_13 l13_14
private lemma o782 (g:Ctx):F g 1 9 11→F g 9 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 1 9 11 12 14 15 l1_9 l9_11 l11_12 l12_14 l14_15
private lemma o783 (g:Ctx):F g 1 9 11→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 1 9 11 13 14 15 l1_9 l9_11 l11_13 l13_14 l14_15
private lemma o784 (g:Ctx):F g 1 9 12→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 1 9 12 13 14 15 l1_9 l9_12 l12_13 l13_14 l14_15
private lemma o785 (g:Ctx):F g 1 10 11→F g 10 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 1 10 11 12 13 14 l1_10 l10_11 l11_12 l12_13 l13_14
private lemma o786 (g:Ctx):F g 2 4 6→F g 4 6 9→F g 6 9 14→F g 9 14 15→False:=k6 g 2 4 6 9 14 15 l2_4 l4_6 l6_9 l9_14 l14_15
private lemma o787 (g:Ctx):F g 2 4 6→F g 4 6 11→F g 6 11 14→F g 11 14 15→False:=k6 g 2 4 6 11 14 15 l2_4 l4_6 l6_11 l11_14 l14_15
private lemma o788 (g:Ctx):F g 2 4 9→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 2 4 9 11 13 14 l2_4 l4_9 l9_11 l11_13 l13_14
private lemma o789 (g:Ctx):F g 2 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 2 9 11 12 13 14 l2_9 l9_11 l11_12 l12_13 l13_14
private lemma o790 (g:Ctx):F g 2 9 11→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 2 9 11 13 14 15 l2_9 l9_11 l11_13 l13_14 l14_15
private lemma o791 (g:Ctx):F g 3 4 5→F g 4 5 7→F g 5 7 9→F g 7 9 10→False:=k6 g 3 4 5 7 9 10 l3_4 l4_5 l5_7 l7_9 l9_10
private lemma o792 (g:Ctx):F g 3 4 5→F g 4 5 7→F g 5 7 10→F g 7 10 14→False:=k6 g 3 4 5 7 10 14 l3_4 l4_5 l5_7 l7_10 l10_14
private lemma o793 (g:Ctx):F g 3 4 6→F g 4 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 3 4 6 7 8 9 l3_4 l4_6 l6_7 l7_8 l8_9
private lemma o794 (g:Ctx):F g 3 4 6→F g 4 6 9→F g 6 9 10→F g 9 10 12→False:=k6 g 3 4 6 9 10 12 l3_4 l4_6 l6_9 l9_10 l10_12
private lemma o795 (g:Ctx):F g 3 4 6→F g 4 6 9→F g 6 9 10→F g 9 10 14→False:=k6 g 3 4 6 9 10 14 l3_4 l4_6 l6_9 l9_10 l10_14
private lemma o796 (g:Ctx):F g 3 4 6→F g 4 6 9→F g 6 9 10→F g 9 10 15→False:=k6 g 3 4 6 9 10 15 l3_4 l4_6 l6_9 l9_10 l10_15
private lemma o797 (g:Ctx):F g 3 4 6→F g 4 6 9→F g 6 9 14→F g 9 14 15→False:=k6 g 3 4 6 9 14 15 l3_4 l4_6 l6_9 l9_14 l14_15
private lemma o798 (g:Ctx):F g 3 4 6→F g 4 6 10→F g 6 10 11→F g 10 11 12→False:=k6 g 3 4 6 10 11 12 l3_4 l4_6 l6_10 l10_11 l11_12
private lemma o799 (g:Ctx):F g 3 4 6→F g 4 6 10→F g 6 10 12→F g 10 12 14→False:=k6 g 3 4 6 10 12 14 l3_4 l4_6 l6_10 l10_12 l12_14
private lemma o800 (g:Ctx):F g 3 4 6→F g 4 6 10→F g 6 10 14→F g 10 14 15→False:=k6 g 3 4 6 10 14 15 l3_4 l4_6 l6_10 l10_14 l14_15
private lemma o801 (g:Ctx):F g 3 4 6→F g 4 6 11→F g 6 11 12→F g 11 12 14→False:=k6 g 3 4 6 11 12 14 l3_4 l4_6 l6_11 l11_12 l12_14
private lemma o802 (g:Ctx):F g 3 4 6→F g 4 6 11→F g 6 11 13→F g 11 13 14→False:=k6 g 3 4 6 11 13 14 l3_4 l4_6 l6_11 l11_13 l13_14
private lemma o803 (g:Ctx):F g 3 4 6→F g 4 6 12→F g 6 12 13→F g 12 13 14→False:=k6 g 3 4 6 12 13 14 l3_4 l4_6 l6_12 l12_13 l13_14
private lemma o804 (g:Ctx):F g 3 4 7→F g 4 7 10→F g 7 10 12→F g 10 12 14→False:=k6 g 3 4 7 10 12 14 l3_4 l4_7 l7_10 l10_12 l12_14
private lemma o805 (g:Ctx):F g 3 4 9→F g 4 9 10→F g 9 10 11→F g 10 11 12→False:=k6 g 3 4 9 10 11 12 l3_4 l4_9 l9_10 l10_11 l11_12
private lemma o806 (g:Ctx):F g 3 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 13→False:=k6 g 3 4 9 11 12 13 l3_4 l4_9 l9_11 l11_12 l12_13
private lemma o807 (g:Ctx):F g 3 4 9→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 3 4 9 11 13 14 l3_4 l4_9 l9_11 l11_13 l13_14
private lemma o808 (g:Ctx):F g 3 4 9→F g 4 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 3 4 9 12 13 14 l3_4 l4_9 l9_12 l12_13 l13_14
private lemma o809 (g:Ctx):F g 3 4 10→F g 4 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 3 4 10 11 13 14 l3_4 l4_10 l10_11 l11_13 l13_14
private lemma o810 (g:Ctx):F g 3 4 10→F g 4 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 3 4 10 12 13 14 l3_4 l4_10 l10_12 l12_13 l13_14
private lemma o811 (g:Ctx):F g 3 5 7→F g 5 7 9→F g 7 9 10→F g 9 10 15→False:=k6 g 3 5 7 9 10 15 l3_5 l5_7 l7_9 l9_10 l10_15
private lemma o812 (g:Ctx):F g 3 6 7→F g 6 7 11→F g 7 11 13→F g 11 13 14→False:=k6 g 3 6 7 11 13 14 l3_6 l6_7 l7_11 l11_13 l13_14
private lemma o813 (g:Ctx):F g 3 6 8→F g 6 8 12→F g 8 12 13→F g 12 13 14→False:=k6 g 3 6 8 12 13 14 l3_6 l6_8 l8_12 l12_13 l13_14
private lemma o814 (g:Ctx):F g 3 6 9→F g 6 9 10→F g 9 10 14→F g 10 14 15→False:=k6 g 3 6 9 10 14 15 l3_6 l6_9 l9_10 l10_14 l14_15
private lemma o815 (g:Ctx):F g 3 6 10→F g 6 10 11→F g 10 11 12→F g 11 12 14→False:=k6 g 3 6 10 11 12 14 l3_6 l6_10 l10_11 l11_12 l12_14
private lemma o816 (g:Ctx):F g 3 6 10→F g 6 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 3 6 10 11 13 14 l3_6 l6_10 l10_11 l11_13 l13_14
private lemma o817 (g:Ctx):F g 3 6 10→F g 6 10 11→F g 10 11 14→F g 11 14 15→False:=k6 g 3 6 10 11 14 15 l3_6 l6_10 l10_11 l11_14 l14_15
private lemma o818 (g:Ctx):F g 3 6 10→F g 6 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 3 6 10 12 13 14 l3_6 l6_10 l10_12 l12_13 l13_14
private lemma o819 (g:Ctx):F g 3 6 11→F g 6 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 3 6 11 12 14 15 l3_6 l6_11 l11_12 l12_14 l14_15
private lemma o820 (g:Ctx):F g 3 6 11→F g 6 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 3 6 11 13 14 15 l3_6 l6_11 l11_13 l13_14 l14_15
private lemma o821 (g:Ctx):F g 3 9 10→F g 9 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 3 9 10 11 13 14 l3_9 l9_10 l10_11 l11_13 l13_14
private lemma o822 (g:Ctx):F g 3 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 3 9 11 12 13 14 l3_9 l9_11 l11_12 l12_13 l13_14
private lemma o823 (g:Ctx):F g 3 9 11→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 3 9 11 13 14 15 l3_9 l9_11 l11_13 l13_14 l14_15
private lemma o824 (g:Ctx):F g 3 9 12→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 3 9 12 13 14 15 l3_9 l9_12 l12_13 l13_14 l14_15
private lemma o825 (g:Ctx):F g 3 10 11→F g 10 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 3 10 11 12 13 14 l3_10 l10_11 l11_12 l12_13 l13_14
private lemma o826 (g:Ctx):F g 4 5 11→F g 5 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 4 5 11 12 13 14 l4_5 l5_11 l11_12 l12_13 l13_14
private lemma o827 (g:Ctx):F g 4 5 11→F g 5 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 4 5 11 12 14 15 l4_5 l5_11 l11_12 l12_14 l14_15
private lemma o828 (g:Ctx):F g 4 6 7→F g 6 7 8→F g 7 8 9→F g 8 9 11→False:=k6 g 4 6 7 8 9 11 l4_6 l6_7 l7_8 l8_9 l9_11
private lemma o829 (g:Ctx):F g 4 6 7→F g 6 7 11→F g 7 11 13→F g 11 13 14→False:=k6 g 4 6 7 11 13 14 l4_6 l6_7 l7_11 l11_13 l13_14
private lemma o830 (g:Ctx):F g 4 6 9→F g 6 9 10→F g 9 10 11→F g 10 11 13→False:=k6 g 4 6 9 10 11 13 l4_6 l6_9 l9_10 l10_11 l11_13
private lemma o831 (g:Ctx):F g 4 6 9→F g 6 9 10→F g 9 10 14→F g 10 14 15→False:=k6 g 4 6 9 10 14 15 l4_6 l6_9 l9_10 l10_14 l14_15
private lemma o832 (g:Ctx):F g 4 6 11→F g 6 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 4 6 11 12 14 15 l4_6 l6_11 l11_12 l12_14 l14_15
private lemma o833 (g:Ctx):F g 4 7 8→F g 7 8 11→F g 8 11 13→F g 11 13 14→False:=k6 g 4 7 8 11 13 14 l4_7 l7_8 l8_11 l11_13 l13_14
private lemma o834 (g:Ctx):F g 4 7 10→F g 7 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 4 7 10 11 13 14 l4_7 l7_10 l10_11 l11_13 l13_14
private lemma o835 (g:Ctx):F g 4 7 10→F g 7 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 4 7 10 12 13 14 l4_7 l7_10 l10_12 l12_13 l13_14
private lemma o836 (g:Ctx):F g 4 7 11→F g 7 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 4 7 11 12 14 15 l4_7 l7_11 l11_12 l12_14 l14_15
private lemma o837 (g:Ctx):F g 4 9 10→F g 9 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 4 9 10 11 13 14 l4_9 l9_10 l10_11 l11_13 l13_14
private lemma o838 (g:Ctx):F g 4 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 4 9 11 12 13 14 l4_9 l9_11 l11_12 l12_13 l13_14
private lemma o839 (g:Ctx):F g 4 9 11→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 4 9 11 13 14 15 l4_9 l9_11 l11_13 l13_14 l14_15
private lemma o840 (g:Ctx):F g 4 9 12→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 4 9 12 13 14 15 l4_9 l9_12 l12_13 l13_14 l14_15
private lemma o841 (g:Ctx):F g 6 7 8→F g 7 8 11→F g 8 11 13→F g 11 13 14→False:=k6 g 6 7 8 11 13 14 l6_7 l7_8 l8_11 l11_13 l13_14
private lemma o842 (g:Ctx):F g 6 7 8→F g 7 8 12→F g 8 12 13→F g 12 13 14→False:=k6 g 6 7 8 12 13 14 l6_7 l7_8 l8_12 l12_13 l13_14
private lemma o843 (g:Ctx):F g 6 7 8→F g 7 8 12→F g 8 12 13→F g 12 13 15→False:=k6 g 6 7 8 12 13 15 l6_7 l7_8 l8_12 l12_13 l13_15
private lemma o844 (g:Ctx):F g 6 7 10→F g 7 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 6 7 10 11 13 14 l6_7 l7_10 l10_11 l11_13 l13_14
private lemma o845 (g:Ctx):F g 6 7 10→F g 7 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 6 7 10 12 13 14 l6_7 l7_10 l10_12 l12_13 l13_14
private lemma o846 (g:Ctx):F g 6 7 11→F g 7 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 6 7 11 12 13 14 l6_7 l7_11 l11_12 l12_13 l13_14
private lemma o847 (g:Ctx):F g 6 7 11→F g 7 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 6 7 11 13 14 15 l6_7 l7_11 l11_13 l13_14 l14_15
private lemma o848 (g:Ctx):F g 6 8 10→F g 8 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 6 8 10 12 13 14 l6_8 l8_10 l10_12 l12_13 l13_14
private lemma o849 (g:Ctx):F g 6 10 11→F g 10 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 6 10 11 13 14 15 l6_10 l10_11 l11_13 l13_14 l14_15
private lemma o850 (g:Ctx):F g 7 10 11→F g 10 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 7 10 11 12 13 14 l7_10 l10_11 l11_12 l12_13 l13_14
private lemma o851 (g:Ctx):F g 9 10 11→F g 10 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 9 10 11 12 13 14 l9_10 l10_11 l11_12 l12_13 l13_14
private lemma o852 (g:Ctx):F g 9 10 11→F g 10 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 9 10 11 12 14 15 l9_10 l10_11 l11_12 l12_14 l14_15
private lemma o853 (g:Ctx):F g 9 10 11→F g 10 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 9 10 11 13 14 15 l9_10 l10_11 l11_13 l13_14 l14_15
private lemma o854 (g:Ctx):F g 9 11 12→F g 11 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 9 11 12 13 14 15 l9_11 l11_12 l12_13 l13_14 l14_15
private lemma o855 (g:Ctx):T g 0 1 3→T g 1 3 5→F g 0 2 4→F g 2 4 5→False:=j44 g 0 5 1 3 2 4 l0_1 l1_3 l3_5 l0_2 l2_4 l4_5
private lemma o856 (g:Ctx):T g 0 1 4→T g 1 4 5→F g 0 2 3→F g 2 3 5→False:=j44 g 0 5 1 4 2 3 l0_1 l1_4 l4_5 l0_2 l2_3 l3_5
private lemma o857 (g:Ctx):T g 0 3 4→T g 3 4 5→F g 0 1 2→F g 1 2 5→False:=j44 g 0 5 3 4 1 2 l0_3 l3_4 l4_5 l0_1 l1_2 l2_5
private lemma o858 (g:Ctx):T g 0 1 4→T g 1 4 6→F g 0 2 5→F g 2 5 6→False:=j44 g 0 6 1 4 2 5 l0_1 l1_4 l4_6 l0_2 l2_5 l5_6
private lemma o859 (g:Ctx):T g 0 3 4→T g 3 4 6→F g 0 2 5→F g 2 5 6→False:=j44 g 0 6 3 4 2 5 l0_3 l3_4 l4_6 l0_2 l2_5 l5_6
private lemma o860 (g:Ctx):T g 0 1 6→F g 0 2 3→F g 2 3 4→F g 3 4 6→False:=j35 g 0 6 1 2 3 4 l0_1 l1_6 l0_2 l2_3 l3_4 l4_6
private lemma o861 (g:Ctx):T g 0 1 6→F g 0 2 3→F g 2 3 5→F g 3 5 6→False:=j35 g 0 6 1 2 3 5 l0_1 l1_6 l0_2 l2_3 l3_5 l5_6
private lemma o862 (g:Ctx):T g 0 1 6→F g 0 2 4→F g 2 4 5→F g 4 5 6→False:=j35 g 0 6 1 2 4 5 l0_1 l1_6 l0_2 l2_4 l4_5 l5_6
private lemma o863 (g:Ctx):T g 0 3 6→F g 0 1 2→F g 1 2 4→F g 2 4 6→False:=j35 g 0 6 3 1 2 4 l0_3 l3_6 l0_1 l1_2 l2_4 l4_6
private lemma o864 (g:Ctx):T g 0 3 6→F g 0 1 2→F g 1 2 5→F g 2 5 6→False:=j35 g 0 6 3 1 2 5 l0_3 l3_6 l0_1 l1_2 l2_5 l5_6
private lemma o865 (g:Ctx):T g 0 3 6→F g 0 2 4→F g 2 4 5→F g 4 5 6→False:=j35 g 0 6 3 2 4 5 l0_3 l3_6 l0_2 l2_4 l4_5 l5_6
private lemma o866 (g:Ctx):T g 0 4 6→F g 0 1 2→F g 1 2 3→F g 2 3 6→False:=j35 g 0 6 4 1 2 3 l0_4 l4_6 l0_1 l1_2 l2_3 l3_6
private lemma o867 (g:Ctx):T g 0 4 6→F g 0 1 2→F g 1 2 5→F g 2 5 6→False:=j35 g 0 6 4 1 2 5 l0_4 l4_6 l0_1 l1_2 l2_5 l5_6
private lemma o868 (g:Ctx):T g 0 1 3→T g 1 3 7→F g 0 2 5→F g 2 5 7→False:=j44 g 0 7 1 3 2 5 l0_1 l1_3 l3_7 l0_2 l2_5 l5_7
private lemma o869 (g:Ctx):T g 0 1 4→T g 1 4 7→F g 0 2 3→F g 2 3 7→False:=j44 g 0 7 1 4 2 3 l0_1 l1_4 l4_7 l0_2 l2_3 l3_7
private lemma o870 (g:Ctx):T g 0 1 4→T g 1 4 7→F g 0 2 5→F g 2 5 7→False:=j44 g 0 7 1 4 2 5 l0_1 l1_4 l4_7 l0_2 l2_5 l5_7
private lemma o871 (g:Ctx):T g 0 1 6→T g 1 6 7→F g 0 2 3→F g 2 3 7→False:=j44 g 0 7 1 6 2 3 l0_1 l1_6 l6_7 l0_2 l2_3 l3_7
private lemma o872 (g:Ctx):T g 0 1 6→T g 1 6 7→F g 0 2 5→F g 2 5 7→False:=j44 g 0 7 1 6 2 5 l0_1 l1_6 l6_7 l0_2 l2_5 l5_7
private lemma o873 (g:Ctx):T g 0 2 4→T g 2 4 7→F g 0 1 5→F g 1 5 7→False:=j44 g 0 7 2 4 1 5 l0_2 l2_4 l4_7 l0_1 l1_5 l5_7
private lemma o874 (g:Ctx):T g 0 2 4→T g 2 4 7→F g 0 3 5→F g 3 5 7→False:=j44 g 0 7 2 4 3 5 l0_2 l2_4 l4_7 l0_3 l3_5 l5_7
private lemma o875 (g:Ctx):T g 0 3 4→T g 3 4 7→F g 0 1 2→F g 1 2 7→False:=j44 g 0 7 3 4 1 2 l0_3 l3_4 l4_7 l0_1 l1_2 l2_7
private lemma o876 (g:Ctx):T g 0 3 4→T g 3 4 7→F g 0 2 5→F g 2 5 7→False:=j44 g 0 7 3 4 2 5 l0_3 l3_4 l4_7 l0_2 l2_5 l5_7
private lemma o877 (g:Ctx):T g 0 3 6→T g 3 6 7→F g 0 1 2→F g 1 2 7→False:=j44 g 0 7 3 6 1 2 l0_3 l3_6 l6_7 l0_1 l1_2 l2_7
private lemma o878 (g:Ctx):T g 0 4 6→T g 4 6 7→F g 0 1 2→F g 1 2 7→False:=j44 g 0 7 4 6 1 2 l0_4 l4_6 l6_7 l0_1 l1_2 l2_7
private lemma o879 (g:Ctx):T g 0 4 6→T g 4 6 7→F g 0 2 3→F g 2 3 7→False:=j44 g 0 7 4 6 2 3 l0_4 l4_6 l6_7 l0_2 l2_3 l3_7
private lemma o880 (g:Ctx):T g 0 6 7→F g 0 1 2→F g 1 2 3→F g 2 3 7→False:=j35 g 0 7 6 1 2 3 l0_6 l6_7 l0_1 l1_2 l2_3 l3_7
private lemma o881 (g:Ctx):T g 0 1 2→T g 1 2 9→F g 0 5 7→F g 5 7 9→False:=j44 g 0 9 1 2 5 7 l0_1 l1_2 l2_9 l0_5 l5_7 l7_9
private lemma o882 (g:Ctx):T g 0 1 3→T g 1 3 9→F g 0 2 4→F g 2 4 9→False:=j44 g 0 9 1 3 2 4 l0_1 l1_3 l3_9 l0_2 l2_4 l4_9
private lemma o883 (g:Ctx):T g 0 1 3→T g 1 3 9→F g 0 2 5→F g 2 5 9→False:=j44 g 0 9 1 3 2 5 l0_1 l1_3 l3_9 l0_2 l2_5 l5_9
private lemma o884 (g:Ctx):T g 0 1 3→T g 1 3 9→F g 0 5 7→F g 5 7 9→False:=j44 g 0 9 1 3 5 7 l0_1 l1_3 l3_9 l0_5 l5_7 l7_9
private lemma o885 (g:Ctx):T g 0 1 4→T g 1 4 9→F g 0 2 3→F g 2 3 9→False:=j44 g 0 9 1 4 2 3 l0_1 l1_4 l4_9 l0_2 l2_3 l3_9
private lemma o886 (g:Ctx):T g 0 1 4→T g 1 4 9→F g 0 5 7→F g 5 7 9→False:=j44 g 0 9 1 4 5 7 l0_1 l1_4 l4_9 l0_5 l5_7 l7_9
private lemma o887 (g:Ctx):T g 0 1 9→F g 0 1 3→F g 1 3 6→F g 3 6 9→False:=j35 g 0 9 1 1 3 6 l0_1 l1_9 l0_1 l1_3 l3_6 l6_9
private lemma o888 (g:Ctx):T g 0 1 9→F g 0 2 3→F g 2 3 4→F g 3 4 9→False:=j35 g 0 9 1 2 3 4 l0_1 l1_9 l0_2 l2_3 l3_4 l4_9
private lemma o889 (g:Ctx):T g 0 1 9→F g 0 2 3→F g 2 3 6→F g 3 6 9→False:=j35 g 0 9 1 2 3 6 l0_1 l1_9 l0_2 l2_3 l3_6 l6_9
private lemma o890 (g:Ctx):T g 0 1 9→F g 0 2 4→F g 2 4 5→F g 4 5 9→False:=j35 g 0 9 1 2 4 5 l0_1 l1_9 l0_2 l2_4 l4_5 l5_9
private lemma o891 (g:Ctx):T g 0 1 9→F g 0 2 4→F g 2 4 6→F g 4 6 9→False:=j35 g 0 9 1 2 4 6 l0_1 l1_9 l0_2 l2_4 l4_6 l6_9
private lemma o892 (g:Ctx):T g 0 1 9→F g 0 2 5→F g 2 5 7→F g 5 7 9→False:=j35 g 0 9 1 2 5 7 l0_1 l1_9 l0_2 l2_5 l5_7 l7_9
private lemma o893 (g:Ctx):T g 0 1 9→F g 0 3 4→F g 3 4 6→F g 4 6 9→False:=j35 g 0 9 1 3 4 6 l0_1 l1_9 l0_3 l3_4 l4_6 l6_9
private lemma o894 (g:Ctx):T g 0 1 9→F g 0 5 7→F g 5 7 8→F g 7 8 9→False:=j35 g 0 9 1 5 7 8 l0_1 l1_9 l0_5 l5_7 l7_8 l8_9
private lemma o895 (g:Ctx):T g 0 3 9→F g 0 1 2→F g 1 2 4→F g 2 4 9→False:=j35 g 0 9 3 1 2 4 l0_3 l3_9 l0_1 l1_2 l2_4 l4_9
private lemma o896 (g:Ctx):T g 0 3 9→F g 0 1 2→F g 1 2 6→F g 2 6 9→False:=j35 g 0 9 3 1 2 6 l0_3 l3_9 l0_1 l1_2 l2_6 l6_9
private lemma o897 (g:Ctx):T g 0 3 9→F g 0 1 4→F g 1 4 6→F g 4 6 9→False:=j35 g 0 9 3 1 4 6 l0_3 l3_9 l0_1 l1_4 l4_6 l6_9
private lemma o898 (g:Ctx):T g 0 3 9→F g 0 2 4→F g 2 4 6→F g 4 6 9→False:=j35 g 0 9 3 2 4 6 l0_3 l3_9 l0_2 l2_4 l4_6 l6_9
private lemma o899 (g:Ctx):T g 0 4 9→F g 0 1 2→F g 1 2 3→F g 2 3 9→False:=j35 g 0 9 4 1 2 3 l0_4 l4_9 l0_1 l1_2 l2_3 l3_9
private lemma o900 (g:Ctx):T g 0 4 9→F g 0 1 3→F g 1 3 6→F g 3 6 9→False:=j35 g 0 9 4 1 3 6 l0_4 l4_9 l0_1 l1_3 l3_6 l6_9
private lemma o901 (g:Ctx):T g 0 4 9→F g 0 6 7→F g 6 7 8→F g 7 8 9→False:=j35 g 0 9 4 6 7 8 l0_4 l4_9 l0_6 l6_7 l7_8 l8_9
private lemma o902 (g:Ctx):T g 0 1 3→T g 1 3 10→F g 0 2 5→F g 2 5 10→False:=j44 g 0 10 1 3 2 5 l0_1 l1_3 l3_10 l0_2 l2_5 l5_10
private lemma o903 (g:Ctx):T g 0 1 4→T g 1 4 10→F g 0 2 5→F g 2 5 10→False:=j44 g 0 10 1 4 2 5 l0_1 l1_4 l4_10 l0_2 l2_5 l5_10
private lemma o904 (g:Ctx):T g 0 1 9→T g 1 9 10→F g 0 2 5→F g 2 5 10→False:=j44 g 0 10 1 9 2 5 l0_1 l1_9 l9_10 l0_2 l2_5 l5_10
private lemma o905 (g:Ctx):T g 0 2 4→T g 2 4 10→F g 0 1 5→F g 1 5 10→False:=j44 g 0 10 2 4 1 5 l0_2 l2_4 l4_10 l0_1 l1_5 l5_10
private lemma o906 (g:Ctx):T g 0 2 4→T g 2 4 10→F g 0 3 5→F g 3 5 10→False:=j44 g 0 10 2 4 3 5 l0_2 l2_4 l4_10 l0_3 l3_5 l5_10
private lemma o907 (g:Ctx):T g 0 3 4→T g 3 4 10→F g 0 2 5→F g 2 5 10→False:=j44 g 0 10 3 4 2 5 l0_3 l3_4 l4_10 l0_2 l2_5 l5_10
private lemma o908 (g:Ctx):T g 0 3 6→T g 3 6 10→F g 0 5 7→F g 5 7 10→False:=j44 g 0 10 3 6 5 7 l0_3 l3_6 l6_10 l0_5 l5_7 l7_10
private lemma o909 (g:Ctx):T g 0 1 10→F g 0 2 4→F g 2 4 9→F g 4 9 10→False:=j35 g 0 10 1 2 4 9 l0_1 l1_10 l0_2 l2_4 l4_9 l9_10
private lemma o910 (g:Ctx):T g 0 1 10→F g 0 4 6→F g 4 6 9→F g 6 9 10→False:=j35 g 0 10 1 4 6 9 l0_1 l1_10 l0_4 l4_6 l6_9 l9_10
private lemma o911 (g:Ctx):T g 0 3 10→F g 0 1 4→F g 1 4 9→F g 4 9 10→False:=j35 g 0 10 3 1 4 9 l0_3 l3_10 l0_1 l1_4 l4_9 l9_10
private lemma o912 (g:Ctx):T g 0 3 10→F g 0 2 4→F g 2 4 9→F g 4 9 10→False:=j35 g 0 10 3 2 4 9 l0_3 l3_10 l0_2 l2_4 l4_9 l9_10
private lemma o913 (g:Ctx):T g 0 3 10→F g 0 4 6→F g 4 6 9→F g 6 9 10→False:=j35 g 0 10 3 4 6 9 l0_3 l3_10 l0_4 l4_6 l6_9 l9_10
private lemma o914 (g:Ctx):T g 0 4 10→F g 0 1 2→F g 1 2 3→F g 2 3 10→False:=j35 g 0 10 4 1 2 3 l0_4 l4_10 l0_1 l1_2 l2_3 l3_10
private lemma o915 (g:Ctx):T g 0 4 10→F g 0 1 3→F g 1 3 9→F g 3 9 10→False:=j35 g 0 10 4 1 3 9 l0_4 l4_10 l0_1 l1_3 l3_9 l9_10
private lemma o916 (g:Ctx):T g 0 4 10→F g 0 1 6→F g 1 6 9→F g 6 9 10→False:=j35 g 0 10 4 1 6 9 l0_4 l4_10 l0_1 l1_6 l6_9 l9_10
private lemma o917 (g:Ctx):T g 0 4 10→F g 0 2 3→F g 2 3 9→F g 3 9 10→False:=j35 g 0 10 4 2 3 9 l0_4 l4_10 l0_2 l2_3 l3_9 l9_10
private lemma o918 (g:Ctx):T g 0 4 10→F g 0 3 6→F g 3 6 9→F g 6 9 10→False:=j35 g 0 10 4 3 6 9 l0_4 l4_10 l0_3 l3_6 l6_9 l9_10
private lemma o919 (g:Ctx):T g 0 9 10→F g 0 1 2→F g 1 2 3→F g 2 3 10→False:=j35 g 0 10 9 1 2 3 l0_9 l9_10 l0_1 l1_2 l2_3 l3_10
private lemma o920 (g:Ctx):T g 0 9 10→F g 0 1 2→F g 1 2 4→F g 2 4 10→False:=j35 g 0 10 9 1 2 4 l0_9 l9_10 l0_1 l1_2 l2_4 l4_10
private lemma o921 (g:Ctx):T g 0 9 10→F g 0 1 3→F g 1 3 6→F g 3 6 10→False:=j35 g 0 10 9 1 3 6 l0_9 l9_10 l0_1 l1_3 l3_6 l6_10
private lemma o922 (g:Ctx):T g 0 9 10→F g 0 1 4→F g 1 4 6→F g 4 6 10→False:=j35 g 0 10 9 1 4 6 l0_9 l9_10 l0_1 l1_4 l4_6 l6_10
private lemma o923 (g:Ctx):T g 0 9 10→F g 0 1 4→F g 1 4 7→F g 4 7 10→False:=j35 g 0 10 9 1 4 7 l0_9 l9_10 l0_1 l1_4 l4_7 l7_10
private lemma o924 (g:Ctx):T g 0 9 10→F g 0 2 3→F g 2 3 5→F g 3 5 10→False:=j35 g 0 10 9 2 3 5 l0_9 l9_10 l0_2 l2_3 l3_5 l5_10
private lemma o925 (g:Ctx):T g 0 9 10→F g 0 2 4→F g 2 4 5→F g 4 5 10→False:=j35 g 0 10 9 2 4 5 l0_9 l9_10 l0_2 l2_4 l4_5 l5_10
private lemma o926 (g:Ctx):T g 0 9 10→F g 0 2 4→F g 2 4 6→F g 4 6 10→False:=j35 g 0 10 9 2 4 6 l0_9 l9_10 l0_2 l2_4 l4_6 l6_10
private lemma o927 (g:Ctx):T g 0 9 10→F g 0 3 4→F g 3 4 6→F g 4 6 10→False:=j35 g 0 10 9 3 4 6 l0_9 l9_10 l0_3 l3_4 l4_6 l6_10
private lemma o928 (g:Ctx):T g 0 9 10→F g 0 4 7→F g 4 7 8→F g 7 8 10→False:=j35 g 0 10 9 4 7 8 l0_9 l9_10 l0_4 l4_7 l7_8 l8_10
private lemma o929 (g:Ctx):T g 0 9 10→F g 0 6 7→F g 6 7 8→F g 7 8 10→False:=j35 g 0 10 9 6 7 8 l0_9 l9_10 l0_6 l6_7 l7_8 l8_10
private lemma o930 (g:Ctx):T g 0 1 9→T g 1 9 11→F g 0 5 7→F g 5 7 11→False:=j44 g 0 11 1 9 5 7 l0_1 l1_9 l9_11 l0_5 l5_7 l7_11
private lemma o931 (g:Ctx):T g 0 4 6→T g 4 6 11→F g 0 3 5→F g 3 5 11→False:=j44 g 0 11 4 6 3 5 l0_4 l4_6 l6_11 l0_3 l3_5 l5_11
private lemma o932 (g:Ctx):T g 0 4 9→T g 4 9 11→F g 0 5 7→F g 5 7 11→False:=j44 g 0 11 4 9 5 7 l0_4 l4_9 l9_11 l0_5 l5_7 l7_11
private lemma o933 (g:Ctx):T g 0 9 11→F g 0 1 2→F g 1 2 3→F g 2 3 11→False:=j35 g 0 11 9 1 2 3 l0_9 l9_11 l0_1 l1_2 l2_3 l3_11
private lemma o934 (g:Ctx):T g 0 9 11→F g 0 1 2→F g 1 2 5→F g 2 5 11→False:=j35 g 0 11 9 1 2 5 l0_9 l9_11 l0_1 l1_2 l2_5 l5_11
private lemma o935 (g:Ctx):T g 0 9 11→F g 0 1 2→F g 1 2 6→F g 2 6 11→False:=j35 g 0 11 9 1 2 6 l0_9 l9_11 l0_1 l1_2 l2_6 l6_11
private lemma o936 (g:Ctx):T g 0 9 11→F g 0 1 3→F g 1 3 6→F g 3 6 11→False:=j35 g 0 11 9 1 3 6 l0_9 l9_11 l0_1 l1_3 l3_6 l6_11
private lemma o937 (g:Ctx):T g 0 9 11→F g 0 1 3→F g 1 3 7→F g 3 7 11→False:=j35 g 0 11 9 1 3 7 l0_9 l9_11 l0_1 l1_3 l3_7 l7_11
private lemma o938 (g:Ctx):T g 0 9 11→F g 0 1 4→F g 1 4 6→F g 4 6 11→False:=j35 g 0 11 9 1 4 6 l0_9 l9_11 l0_1 l1_4 l4_6 l6_11
private lemma o939 (g:Ctx):T g 0 9 11→F g 0 2 3→F g 2 3 5→F g 3 5 11→False:=j35 g 0 11 9 2 3 5 l0_9 l9_11 l0_2 l2_3 l3_5 l5_11
private lemma o940 (g:Ctx):T g 0 9 11→F g 0 3 4→F g 3 4 6→F g 4 6 11→False:=j35 g 0 11 9 3 4 6 l0_9 l9_11 l0_3 l3_4 l4_6 l6_11
private lemma o941 (g:Ctx):T g 0 9 11→F g 0 3 4→F g 3 4 7→F g 4 7 11→False:=j35 g 0 11 9 3 4 7 l0_9 l9_11 l0_3 l3_4 l4_7 l7_11
private lemma o942 (g:Ctx):T g 0 9 11→F g 0 3 4→F g 3 4 8→F g 4 8 11→False:=j35 g 0 11 9 3 4 8 l0_9 l9_11 l0_3 l3_4 l4_8 l8_11
private lemma o943 (g:Ctx):T g 0 9 11→F g 0 3 7→F g 3 7 8→F g 7 8 11→False:=j35 g 0 11 9 3 7 8 l0_9 l9_11 l0_3 l3_7 l7_8 l8_11
private lemma o944 (g:Ctx):T g 0 9 11→F g 0 3 7→F g 3 7 10→F g 7 10 11→False:=j35 g 0 11 9 3 7 10 l0_9 l9_11 l0_3 l3_7 l7_10 l10_11
private lemma o945 (g:Ctx):T g 0 9 11→F g 0 4 5→F g 4 5 7→F g 5 7 11→False:=j35 g 0 11 9 4 5 7 l0_9 l9_11 l0_4 l4_5 l5_7 l7_11
private lemma o946 (g:Ctx):T g 0 9 11→F g 0 5 7→F g 5 7 10→F g 7 10 11→False:=j35 g 0 11 9 5 7 10 l0_9 l9_11 l0_5 l5_7 l7_10 l10_11
private lemma o947 (g:Ctx):T g 0 9 11→F g 0 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 0 11 9 6 7 8 l0_9 l9_11 l0_6 l6_7 l7_8 l8_11
private lemma o948 (g:Ctx):T g 0 9 12→F g 0 1 4→F g 1 4 11→F g 4 11 12→False:=j35 g 0 12 9 1 4 11 l0_9 l9_12 l0_1 l1_4 l4_11 l11_12
private lemma o949 (g:Ctx):T g 0 9 12→F g 0 3 6→F g 3 6 11→F g 6 11 12→False:=j35 g 0 12 9 3 6 11 l0_9 l9_12 l0_3 l3_6 l6_11 l11_12
private lemma o950 (g:Ctx):T g 0 9 12→F g 0 4 7→F g 4 7 11→F g 7 11 12→False:=j35 g 0 12 9 4 7 11 l0_9 l9_12 l0_4 l4_7 l7_11 l11_12
private lemma o951 (g:Ctx):T g 0 3 9→T g 3 9 13→F g 0 9 12→F g 9 12 13→False:=j44 g 0 13 3 9 9 12 l0_3 l3_9 l9_13 l0_9 l9_12 l12_13
private lemma o952 (g:Ctx):T g 1 3 4→T g 3 4 6→F g 1 2 5→F g 2 5 6→False:=j44 g 1 6 3 4 2 5 l1_3 l3_4 l4_6 l1_2 l2_5 l5_6
private lemma o953 (g:Ctx):T g 1 3 6→F g 1 2 3→F g 2 3 4→F g 3 4 6→False:=j35 g 1 6 3 2 3 4 l1_3 l3_6 l1_2 l2_3 l3_4 l4_6
private lemma o954 (g:Ctx):T g 1 3 6→F g 1 2 4→F g 2 4 5→F g 4 5 6→False:=j35 g 1 6 3 2 4 5 l1_3 l3_6 l1_2 l2_4 l4_5 l5_6
private lemma o955 (g:Ctx):T g 1 4 6→F g 1 2 3→F g 2 3 5→F g 3 5 6→False:=j35 g 1 6 4 2 3 5 l1_4 l4_6 l1_2 l2_3 l3_5 l5_6
private lemma o956 (g:Ctx):T g 1 2 4→T g 2 4 7→F g 1 2 3→F g 2 3 7→False:=j44 g 1 7 2 4 2 3 l1_2 l2_4 l4_7 l1_2 l2_3 l3_7
private lemma o957 (g:Ctx):T g 1 3 4→T g 3 4 7→F g 1 2 5→F g 2 5 7→False:=j44 g 1 7 3 4 2 5 l1_3 l3_4 l4_7 l1_2 l2_5 l5_7
private lemma o958 (g:Ctx):T g 1 3 6→T g 3 6 7→F g 1 2 3→F g 2 3 7→False:=j44 g 1 7 3 6 2 3 l1_3 l3_6 l6_7 l1_2 l2_3 l3_7
private lemma o959 (g:Ctx):T g 1 3 6→T g 3 6 7→F g 1 2 5→F g 2 5 7→False:=j44 g 1 7 3 6 2 5 l1_3 l3_6 l6_7 l1_2 l2_5 l5_7
private lemma o960 (g:Ctx):T g 1 3 6→T g 3 6 7→F g 1 4 5→F g 4 5 7→False:=j44 g 1 7 3 6 4 5 l1_3 l3_6 l6_7 l1_4 l4_5 l5_7
private lemma o961 (g:Ctx):T g 1 4 6→T g 4 6 7→F g 1 2 3→F g 2 3 7→False:=j44 g 1 7 4 6 2 3 l1_4 l4_6 l6_7 l1_2 l2_3 l3_7
private lemma o962 (g:Ctx):T g 1 4 6→T g 4 6 7→F g 1 2 5→F g 2 5 7→False:=j44 g 1 7 4 6 2 5 l1_4 l4_6 l6_7 l1_2 l2_5 l5_7
private lemma o963 (g:Ctx):T g 1 4 7→F g 1 2 3→F g 2 3 5→F g 3 5 7→False:=j35 g 1 7 4 2 3 5 l1_4 l4_7 l1_2 l2_3 l3_5 l5_7
private lemma o964 (g:Ctx):T g 1 6 7→F g 1 2 3→F g 2 3 5→F g 3 5 7→False:=j35 g 1 7 6 2 3 5 l1_6 l6_7 l1_2 l2_3 l3_5 l5_7
private lemma o965 (g:Ctx):T g 1 3 9→F g 1 2 4→F g 2 4 6→F g 4 6 9→False:=j35 g 1 9 3 2 4 6 l1_3 l3_9 l1_2 l2_4 l4_6 l6_9
private lemma o966 (g:Ctx):T g 1 3 9→F g 1 2 5→F g 2 5 7→F g 5 7 9→False:=j35 g 1 9 3 2 5 7 l1_3 l3_9 l1_2 l2_5 l5_7 l7_9
private lemma o967 (g:Ctx):T g 1 3 9→F g 1 2 5→F g 2 5 8→F g 5 8 9→False:=j35 g 1 9 3 2 5 8 l1_3 l3_9 l1_2 l2_5 l5_8 l8_9
private lemma o968 (g:Ctx):T g 1 3 9→F g 1 4 7→F g 4 7 8→F g 7 8 9→False:=j35 g 1 9 3 4 7 8 l1_3 l3_9 l1_4 l4_7 l7_8 l8_9
private lemma o969 (g:Ctx):T g 1 4 9→F g 1 2 3→F g 2 3 5→F g 3 5 9→False:=j35 g 1 9 4 2 3 5 l1_4 l4_9 l1_2 l2_3 l3_5 l5_9
private lemma o970 (g:Ctx):T g 1 4 9→F g 1 2 3→F g 2 3 6→F g 3 6 9→False:=j35 g 1 9 4 2 3 6 l1_4 l4_9 l1_2 l2_3 l3_6 l6_9
private lemma o971 (g:Ctx):T g 1 4 9→F g 1 2 3→F g 2 3 7→F g 3 7 9→False:=j35 g 1 9 4 2 3 7 l1_4 l4_9 l1_2 l2_3 l3_7 l7_9
private lemma o972 (g:Ctx):T g 1 4 9→F g 1 2 3→F g 2 3 8→F g 3 8 9→False:=j35 g 1 9 4 2 3 8 l1_4 l4_9 l1_2 l2_3 l3_8 l8_9
private lemma o973 (g:Ctx):T g 1 4 9→F g 1 2 5→F g 2 5 7→F g 5 7 9→False:=j35 g 1 9 4 2 5 7 l1_4 l4_9 l1_2 l2_5 l5_7 l7_9
private lemma o974 (g:Ctx):T g 1 4 9→F g 1 2 5→F g 2 5 8→F g 5 8 9→False:=j35 g 1 9 4 2 5 8 l1_4 l4_9 l1_2 l2_5 l5_8 l8_9
private lemma o975 (g:Ctx):T g 1 4 9→F g 1 3 7→F g 3 7 8→F g 7 8 9→False:=j35 g 1 9 4 3 7 8 l1_4 l4_9 l1_3 l3_7 l7_8 l8_9
private lemma o976 (g:Ctx):T g 1 4 9→F g 1 6 7→F g 6 7 8→F g 7 8 9→False:=j35 g 1 9 4 6 7 8 l1_4 l4_9 l1_6 l6_7 l7_8 l8_9
private lemma o977 (g:Ctx):T g 1 6 9→F g 1 2 3→F g 2 3 4→F g 3 4 9→False:=j35 g 1 9 6 2 3 4 l1_6 l6_9 l1_2 l2_3 l3_4 l4_9
private lemma o978 (g:Ctx):T g 1 6 9→F g 1 2 4→F g 2 4 5→F g 4 5 9→False:=j35 g 1 9 6 2 4 5 l1_6 l6_9 l1_2 l2_4 l4_5 l5_9
private lemma o979 (g:Ctx):T g 1 6 9→F g 1 2 5→F g 2 5 7→F g 5 7 9→False:=j35 g 1 9 6 2 5 7 l1_6 l6_9 l1_2 l2_5 l5_7 l7_9
private lemma o980 (g:Ctx):T g 1 2 6→T g 2 6 10→F g 1 5 7→F g 5 7 10→False:=j44 g 1 10 2 6 5 7 l1_2 l2_6 l6_10 l1_5 l5_7 l7_10
private lemma o981 (g:Ctx):T g 1 3 4→T g 3 4 10→F g 1 2 5→F g 2 5 10→False:=j44 g 1 10 3 4 2 5 l1_3 l3_4 l4_10 l1_2 l2_5 l5_10
private lemma o982 (g:Ctx):T g 1 3 4→T g 3 4 10→F g 1 5 8→F g 5 8 10→False:=j44 g 1 10 3 4 5 8 l1_3 l3_4 l4_10 l1_5 l5_8 l8_10
private lemma o983 (g:Ctx):T g 1 3 6→T g 3 6 10→F g 1 2 5→F g 2 5 10→False:=j44 g 1 10 3 6 2 5 l1_3 l3_6 l6_10 l1_2 l2_5 l5_10
private lemma o984 (g:Ctx):T g 1 3 6→T g 3 6 10→F g 1 2 7→F g 2 7 10→False:=j44 g 1 10 3 6 2 7 l1_3 l3_6 l6_10 l1_2 l2_7 l7_10
private lemma o985 (g:Ctx):T g 1 3 6→T g 3 6 10→F g 1 5 7→F g 5 7 10→False:=j44 g 1 10 3 6 5 7 l1_3 l3_6 l6_10 l1_5 l5_7 l7_10
private lemma o986 (g:Ctx):T g 1 3 9→T g 3 9 10→F g 1 2 4→F g 2 4 10→False:=j44 g 1 10 3 9 2 4 l1_3 l3_9 l9_10 l1_2 l2_4 l4_10
private lemma o987 (g:Ctx):T g 1 3 9→T g 3 9 10→F g 1 2 7→F g 2 7 10→False:=j44 g 1 10 3 9 2 7 l1_3 l3_9 l9_10 l1_2 l2_7 l7_10
private lemma o988 (g:Ctx):T g 1 4 6→T g 4 6 10→F g 1 2 5→F g 2 5 10→False:=j44 g 1 10 4 6 2 5 l1_4 l4_6 l6_10 l1_2 l2_5 l5_10
private lemma o989 (g:Ctx):T g 1 4 6→T g 4 6 10→F g 1 2 7→F g 2 7 10→False:=j44 g 1 10 4 6 2 7 l1_4 l4_6 l6_10 l1_2 l2_7 l7_10
private lemma o990 (g:Ctx):T g 1 6 9→T g 6 9 10→F g 1 2 3→F g 2 3 10→False:=j44 g 1 10 6 9 2 3 l1_6 l6_9 l9_10 l1_2 l2_3 l3_10
private lemma o991 (g:Ctx):T g 1 6 9→T g 6 9 10→F g 1 2 5→F g 2 5 10→False:=j44 g 1 10 6 9 2 5 l1_6 l6_9 l9_10 l1_2 l2_5 l5_10
private lemma o992 (g:Ctx):T g 1 6 9→T g 6 9 10→F g 1 3 5→F g 3 5 10→False:=j44 g 1 10 6 9 3 5 l1_6 l6_9 l9_10 l1_3 l3_5 l5_10
private lemma o993 (g:Ctx):T g 1 6 9→T g 6 9 10→F g 1 4 6→F g 4 6 10→False:=j44 g 1 10 6 9 4 6 l1_6 l6_9 l9_10 l1_4 l4_6 l6_10
private lemma o994 (g:Ctx):T g 1 3 10→F g 1 2 5→F g 2 5 7→F g 5 7 10→False:=j35 g 1 10 3 2 5 7 l1_3 l3_10 l1_2 l2_5 l5_7 l7_10
private lemma o995 (g:Ctx):T g 1 3 10→F g 1 4 6→F g 4 6 9→F g 6 9 10→False:=j35 g 1 10 3 4 6 9 l1_3 l3_10 l1_4 l4_6 l6_9 l9_10
private lemma o996 (g:Ctx):T g 1 4 10→F g 1 2 3→F g 2 3 5→F g 3 5 10→False:=j35 g 1 10 4 2 3 5 l1_4 l4_10 l1_2 l2_3 l3_5 l5_10
private lemma o997 (g:Ctx):T g 1 4 10→F g 1 2 3→F g 2 3 9→F g 3 9 10→False:=j35 g 1 10 4 2 3 9 l1_4 l4_10 l1_2 l2_3 l3_9 l9_10
private lemma o998 (g:Ctx):T g 1 4 10→F g 1 2 5→F g 2 5 6→F g 5 6 10→False:=j35 g 1 10 4 2 5 6 l1_4 l4_10 l1_2 l2_5 l5_6 l6_10
private lemma o999 (g:Ctx):T g 1 4 10→F g 1 2 5→F g 2 5 7→F g 5 7 10→False:=j35 g 1 10 4 2 5 7 l1_4 l4_10 l1_2 l2_5 l5_7 l7_10
private lemma o1000 (g:Ctx):T g 1 4 10→F g 1 2 6→F g 2 6 9→F g 6 9 10→False:=j35 g 1 10 4 2 6 9 l1_4 l4_10 l1_2 l2_6 l6_9 l9_10
private lemma o1001 (g:Ctx):T g 1 4 10→F g 1 3 6→F g 3 6 9→F g 6 9 10→False:=j35 g 1 10 4 3 6 9 l1_4 l4_10 l1_3 l3_6 l6_9 l9_10
private lemma o1002 (g:Ctx):T g 1 6 10→F g 1 2 4→F g 2 4 5→F g 4 5 10→False:=j35 g 1 10 6 2 4 5 l1_6 l6_10 l1_2 l2_4 l4_5 l5_10
private lemma o1003 (g:Ctx):T g 1 6 10→F g 1 2 5→F g 2 5 7→F g 5 7 10→False:=j35 g 1 10 6 2 5 7 l1_6 l6_10 l1_2 l2_5 l5_7 l7_10
private lemma o1004 (g:Ctx):T g 1 6 10→F g 1 4 6→F g 4 6 9→F g 6 9 10→False:=j35 g 1 10 6 4 6 9 l1_6 l6_10 l1_4 l4_6 l6_9 l9_10
private lemma o1005 (g:Ctx):T g 1 9 10→F g 1 2 3→F g 2 3 4→F g 3 4 10→False:=j35 g 1 10 9 2 3 4 l1_9 l9_10 l1_2 l2_3 l3_4 l4_10
private lemma o1006 (g:Ctx):T g 1 9 10→F g 1 2 3→F g 2 3 5→F g 3 5 10→False:=j35 g 1 10 9 2 3 5 l1_9 l9_10 l1_2 l2_3 l3_5 l5_10
private lemma o1007 (g:Ctx):T g 1 9 10→F g 1 2 3→F g 2 3 7→F g 3 7 10→False:=j35 g 1 10 9 2 3 7 l1_9 l9_10 l1_2 l2_3 l3_7 l7_10
private lemma o1008 (g:Ctx):T g 1 9 10→F g 1 2 3→F g 2 3 8→F g 3 8 10→False:=j35 g 1 10 9 2 3 8 l1_9 l9_10 l1_2 l2_3 l3_8 l8_10
private lemma o1009 (g:Ctx):T g 1 9 10→F g 1 2 4→F g 2 4 5→F g 4 5 10→False:=j35 g 1 10 9 2 4 5 l1_9 l9_10 l1_2 l2_4 l4_5 l5_10
private lemma o1010 (g:Ctx):T g 1 9 10→F g 1 2 4→F g 2 4 6→F g 4 6 10→False:=j35 g 1 10 9 2 4 6 l1_9 l9_10 l1_2 l2_4 l4_6 l6_10
private lemma o1011 (g:Ctx):T g 1 9 10→F g 1 2 4→F g 2 4 8→F g 4 8 10→False:=j35 g 1 10 9 2 4 8 l1_9 l9_10 l1_2 l2_4 l4_8 l8_10
private lemma o1012 (g:Ctx):T g 1 9 10→F g 1 2 5→F g 2 5 7→F g 5 7 10→False:=j35 g 1 10 9 2 5 7 l1_9 l9_10 l1_2 l2_5 l5_7 l7_10
private lemma o1013 (g:Ctx):T g 1 9 10→F g 1 2 5→F g 2 5 8→F g 5 8 10→False:=j35 g 1 10 9 2 5 8 l1_9 l9_10 l1_2 l2_5 l5_8 l8_10
private lemma o1014 (g:Ctx):T g 1 9 10→F g 1 3 4→F g 3 4 6→F g 4 6 10→False:=j35 g 1 10 9 3 4 6 l1_9 l9_10 l1_3 l3_4 l4_6 l6_10
private lemma o1015 (g:Ctx):T g 1 9 10→F g 1 3 4→F g 3 4 7→F g 4 7 10→False:=j35 g 1 10 9 3 4 7 l1_9 l9_10 l1_3 l3_4 l4_7 l7_10
private lemma o1016 (g:Ctx):T g 1 9 10→F g 1 3 5→F g 3 5 7→F g 5 7 10→False:=j35 g 1 10 9 3 5 7 l1_9 l9_10 l1_3 l3_5 l5_7 l7_10
private lemma o1017 (g:Ctx):T g 1 9 10→F g 1 4 5→F g 4 5 7→F g 5 7 10→False:=j35 g 1 10 9 4 5 7 l1_9 l9_10 l1_4 l4_5 l5_7 l7_10
private lemma o1018 (g:Ctx):T g 1 9 10→F g 1 4 5→F g 4 5 8→F g 5 8 10→False:=j35 g 1 10 9 4 5 8 l1_9 l9_10 l1_4 l4_5 l5_8 l8_10
private lemma o1019 (g:Ctx):T g 1 9 10→F g 1 6 7→F g 6 7 8→F g 7 8 10→False:=j35 g 1 10 9 6 7 8 l1_9 l9_10 l1_6 l6_7 l7_8 l8_10
private lemma o1020 (g:Ctx):T g 1 2 6→T g 2 6 11→F g 1 5 8→F g 5 8 11→False:=j44 g 1 11 2 6 5 8 l1_2 l2_6 l6_11 l1_5 l5_8 l8_11
private lemma o1021 (g:Ctx):T g 1 3 6→T g 3 6 11→F g 1 2 7→F g 2 7 11→False:=j44 g 1 11 3 6 2 7 l1_3 l3_6 l6_11 l1_2 l2_7 l7_11
private lemma o1022 (g:Ctx):T g 1 3 6→T g 3 6 11→F g 1 5 7→F g 5 7 11→False:=j44 g 1 11 3 6 5 7 l1_3 l3_6 l6_11 l1_5 l5_7 l7_11
private lemma o1023 (g:Ctx):T g 1 3 6→T g 3 6 11→F g 1 5 8→F g 5 8 11→False:=j44 g 1 11 3 6 5 8 l1_3 l3_6 l6_11 l1_5 l5_8 l8_11
private lemma o1024 (g:Ctx):T g 1 3 9→T g 3 9 11→F g 1 2 7→F g 2 7 11→False:=j44 g 1 11 3 9 2 7 l1_3 l3_9 l9_11 l1_2 l2_7 l7_11
private lemma o1025 (g:Ctx):T g 1 3 9→T g 3 9 11→F g 1 2 8→F g 2 8 11→False:=j44 g 1 11 3 9 2 8 l1_3 l3_9 l9_11 l1_2 l2_8 l8_11
private lemma o1026 (g:Ctx):T g 1 3 9→T g 3 9 11→F g 1 4 6→F g 4 6 11→False:=j44 g 1 11 3 9 4 6 l1_3 l3_9 l9_11 l1_4 l4_6 l6_11
private lemma o1027 (g:Ctx):T g 1 3 9→T g 3 9 11→F g 1 5 7→F g 5 7 11→False:=j44 g 1 11 3 9 5 7 l1_3 l3_9 l9_11 l1_5 l5_7 l7_11
private lemma o1028 (g:Ctx):T g 1 4 6→T g 4 6 11→F g 1 2 7→F g 2 7 11→False:=j44 g 1 11 4 6 2 7 l1_4 l4_6 l6_11 l1_2 l2_7 l7_11
private lemma o1029 (g:Ctx):T g 1 4 6→T g 4 6 11→F g 1 2 8→F g 2 8 11→False:=j44 g 1 11 4 6 2 8 l1_4 l4_6 l6_11 l1_2 l2_8 l8_11
private lemma o1030 (g:Ctx):T g 1 4 9→T g 4 9 11→F g 1 2 7→F g 2 7 11→False:=j44 g 1 11 4 9 2 7 l1_4 l4_9 l9_11 l1_2 l2_7 l7_11
private lemma o1031 (g:Ctx):T g 1 6 9→T g 6 9 11→F g 1 2 5→F g 2 5 11→False:=j44 g 1 11 6 9 2 5 l1_6 l6_9 l9_11 l1_2 l2_5 l5_11
private lemma o1032 (g:Ctx):T g 1 6 9→T g 6 9 11→F g 1 2 7→F g 2 7 11→False:=j44 g 1 11 6 9 2 7 l1_6 l6_9 l9_11 l1_2 l2_7 l7_11
private lemma o1033 (g:Ctx):T g 1 6 9→T g 6 9 11→F g 1 2 8→F g 2 8 11→False:=j44 g 1 11 6 9 2 8 l1_6 l6_9 l9_11 l1_2 l2_8 l8_11
private lemma o1034 (g:Ctx):T g 1 6 9→T g 6 9 11→F g 1 3 5→F g 3 5 11→False:=j44 g 1 11 6 9 3 5 l1_6 l6_9 l9_11 l1_3 l3_5 l5_11
private lemma o1035 (g:Ctx):T g 1 6 9→T g 6 9 11→F g 1 4 10→F g 4 10 11→False:=j44 g 1 11 6 9 4 10 l1_6 l6_9 l9_11 l1_4 l4_10 l10_11
private lemma o1036 (g:Ctx):T g 1 6 10→T g 6 10 11→F g 1 2 5→F g 2 5 11→False:=j44 g 1 11 6 10 2 5 l1_6 l6_10 l10_11 l1_2 l2_5 l5_11
private lemma o1037 (g:Ctx):T g 1 9 11→F g 1 2 3→F g 2 3 4→F g 3 4 11→False:=j35 g 1 11 9 2 3 4 l1_9 l9_11 l1_2 l2_3 l3_4 l4_11
private lemma o1038 (g:Ctx):T g 1 9 11→F g 1 2 3→F g 2 3 6→F g 3 6 11→False:=j35 g 1 11 9 2 3 6 l1_9 l9_11 l1_2 l2_3 l3_6 l6_11
private lemma o1039 (g:Ctx):T g 1 9 11→F g 1 2 3→F g 2 3 7→F g 3 7 11→False:=j35 g 1 11 9 2 3 7 l1_9 l9_11 l1_2 l2_3 l3_7 l7_11
private lemma o1040 (g:Ctx):T g 1 9 11→F g 1 2 3→F g 2 3 8→F g 3 8 11→False:=j35 g 1 11 9 2 3 8 l1_9 l9_11 l1_2 l2_3 l3_8 l8_11
private lemma o1041 (g:Ctx):T g 1 9 11→F g 1 2 4→F g 2 4 6→F g 4 6 11→False:=j35 g 1 11 9 2 4 6 l1_9 l9_11 l1_2 l2_4 l4_6 l6_11
private lemma o1042 (g:Ctx):T g 1 9 11→F g 1 2 4→F g 2 4 8→F g 4 8 11→False:=j35 g 1 11 9 2 4 8 l1_9 l9_11 l1_2 l2_4 l4_8 l8_11
private lemma o1043 (g:Ctx):T g 1 9 11→F g 1 2 4→F g 2 4 10→F g 4 10 11→False:=j35 g 1 11 9 2 4 10 l1_9 l9_11 l1_2 l2_4 l4_10 l10_11
private lemma o1044 (g:Ctx):T g 1 9 11→F g 1 2 5→F g 2 5 7→F g 5 7 11→False:=j35 g 1 11 9 2 5 7 l1_9 l9_11 l1_2 l2_5 l5_7 l7_11
private lemma o1045 (g:Ctx):T g 1 9 11→F g 1 2 5→F g 2 5 8→F g 5 8 11→False:=j35 g 1 11 9 2 5 8 l1_9 l9_11 l1_2 l2_5 l5_8 l8_11
private lemma o1046 (g:Ctx):T g 1 9 11→F g 1 2 6→F g 2 6 8→F g 6 8 11→False:=j35 g 1 11 9 2 6 8 l1_9 l9_11 l1_2 l2_6 l6_8 l8_11
private lemma o1047 (g:Ctx):T g 1 9 11→F g 1 2 6→F g 2 6 10→F g 6 10 11→False:=j35 g 1 11 9 2 6 10 l1_9 l9_11 l1_2 l2_6 l6_10 l10_11
private lemma o1048 (g:Ctx):T g 1 9 11→F g 1 2 7→F g 2 7 8→F g 7 8 11→False:=j35 g 1 11 9 2 7 8 l1_9 l9_11 l1_2 l2_7 l7_8 l8_11
private lemma o1049 (g:Ctx):T g 1 9 11→F g 1 2 7→F g 2 7 10→F g 7 10 11→False:=j35 g 1 11 9 2 7 10 l1_9 l9_11 l1_2 l2_7 l7_10 l10_11
private lemma o1050 (g:Ctx):T g 1 9 11→F g 1 3 4→F g 3 4 6→F g 4 6 11→False:=j35 g 1 11 9 3 4 6 l1_9 l9_11 l1_3 l3_4 l4_6 l6_11
private lemma o1051 (g:Ctx):T g 1 9 11→F g 1 3 4→F g 3 4 7→F g 4 7 11→False:=j35 g 1 11 9 3 4 7 l1_9 l9_11 l1_3 l3_4 l4_7 l7_11
private lemma o1052 (g:Ctx):T g 1 9 11→F g 1 3 4→F g 3 4 8→F g 4 8 11→False:=j35 g 1 11 9 3 4 8 l1_9 l9_11 l1_3 l3_4 l4_8 l8_11
private lemma o1053 (g:Ctx):T g 1 9 11→F g 1 3 5→F g 3 5 7→F g 5 7 11→False:=j35 g 1 11 9 3 5 7 l1_9 l9_11 l1_3 l3_5 l5_7 l7_11
private lemma o1054 (g:Ctx):T g 1 9 11→F g 1 3 7→F g 3 7 8→F g 7 8 11→False:=j35 g 1 11 9 3 7 8 l1_9 l9_11 l1_3 l3_7 l7_8 l8_11
private lemma o1055 (g:Ctx):T g 1 9 11→F g 1 3 7→F g 3 7 10→F g 7 10 11→False:=j35 g 1 11 9 3 7 10 l1_9 l9_11 l1_3 l3_7 l7_10 l10_11
private lemma o1056 (g:Ctx):T g 1 9 11→F g 1 4 5→F g 4 5 7→F g 5 7 11→False:=j35 g 1 11 9 4 5 7 l1_9 l9_11 l1_4 l4_5 l5_7 l7_11
private lemma o1057 (g:Ctx):T g 1 9 11→F g 1 4 5→F g 4 5 8→F g 5 8 11→False:=j35 g 1 11 9 4 5 8 l1_9 l9_11 l1_4 l4_5 l5_8 l8_11
private lemma o1058 (g:Ctx):T g 1 9 11→F g 1 4 6→F g 4 6 8→F g 6 8 11→False:=j35 g 1 11 9 4 6 8 l1_9 l9_11 l1_4 l4_6 l6_8 l8_11
private lemma o1059 (g:Ctx):T g 1 9 11→F g 1 4 6→F g 4 6 10→F g 6 10 11→False:=j35 g 1 11 9 4 6 10 l1_9 l9_11 l1_4 l4_6 l6_10 l10_11
private lemma o1060 (g:Ctx):T g 1 9 11→F g 1 4 7→F g 4 7 8→F g 7 8 11→False:=j35 g 1 11 9 4 7 8 l1_9 l9_11 l1_4 l4_7 l7_8 l8_11
private lemma o1061 (g:Ctx):T g 1 9 11→F g 1 4 7→F g 4 7 10→F g 7 10 11→False:=j35 g 1 11 9 4 7 10 l1_9 l9_11 l1_4 l4_7 l7_10 l10_11
private lemma o1062 (g:Ctx):T g 1 9 11→F g 1 5 7→F g 5 7 10→F g 7 10 11→False:=j35 g 1 11 9 5 7 10 l1_9 l9_11 l1_5 l5_7 l7_10 l10_11
private lemma o1063 (g:Ctx):T g 1 9 11→F g 1 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 1 11 9 6 7 8 l1_9 l9_11 l1_6 l6_7 l7_8 l8_11
private lemma o1064 (g:Ctx):T g 1 10 11→F g 1 2 3→F g 2 3 4→F g 3 4 11→False:=j35 g 1 11 10 2 3 4 l1_10 l10_11 l1_2 l2_3 l3_4 l4_11
private lemma o1065 (g:Ctx):T g 1 10 11→F g 1 2 3→F g 2 3 7→F g 3 7 11→False:=j35 g 1 11 10 2 3 7 l1_10 l10_11 l1_2 l2_3 l3_7 l7_11
private lemma o1066 (g:Ctx):T g 1 10 11→F g 1 4 5→F g 4 5 7→F g 5 7 11→False:=j35 g 1 11 10 4 5 7 l1_10 l10_11 l1_4 l4_5 l5_7 l7_11
private lemma o1067 (g:Ctx):T g 1 3 12→F g 1 2 6→F g 2 6 11→F g 6 11 12→False:=j35 g 1 12 3 2 6 11 l1_3 l3_12 l1_2 l2_6 l6_11 l11_12
private lemma o1068 (g:Ctx):T g 1 3 12→F g 1 4 6→F g 4 6 11→F g 6 11 12→False:=j35 g 1 12 3 4 6 11 l1_3 l3_12 l1_4 l4_6 l6_11 l11_12
private lemma o1069 (g:Ctx):T g 1 3 12→F g 1 4 10→F g 4 10 11→F g 10 11 12→False:=j35 g 1 12 3 4 10 11 l1_3 l3_12 l1_4 l4_10 l10_11 l11_12
private lemma o1070 (g:Ctx):T g 1 4 12→F g 1 3 6→F g 3 6 11→F g 6 11 12→False:=j35 g 1 12 4 3 6 11 l1_4 l4_12 l1_3 l3_6 l6_11 l11_12
private lemma o1071 (g:Ctx):T g 1 4 12→F g 1 3 10→F g 3 10 11→F g 10 11 12→False:=j35 g 1 12 4 3 10 11 l1_4 l4_12 l1_3 l3_10 l10_11 l11_12
private lemma o1072 (g:Ctx):T g 1 9 12→F g 1 2 3→F g 2 3 6→F g 3 6 12→False:=j35 g 1 12 9 2 3 6 l1_9 l9_12 l1_2 l2_3 l3_6 l6_12
private lemma o1073 (g:Ctx):T g 1 9 12→F g 1 2 4→F g 2 4 10→F g 4 10 12→False:=j35 g 1 12 9 2 4 10 l1_9 l9_12 l1_2 l2_4 l4_10 l10_12
private lemma o1074 (g:Ctx):T g 1 9 12→F g 1 2 4→F g 2 4 11→F g 4 11 12→False:=j35 g 1 12 9 2 4 11 l1_9 l9_12 l1_2 l2_4 l4_11 l11_12
private lemma o1075 (g:Ctx):T g 1 9 12→F g 1 2 6→F g 2 6 11→F g 6 11 12→False:=j35 g 1 12 9 2 6 11 l1_9 l9_12 l1_2 l2_6 l6_11 l11_12
private lemma o1076 (g:Ctx):T g 1 9 12→F g 1 3 4→F g 3 4 11→F g 4 11 12→False:=j35 g 1 12 9 3 4 11 l1_9 l9_12 l1_3 l3_4 l4_11 l11_12
private lemma o1077 (g:Ctx):T g 1 9 12→F g 1 3 6→F g 3 6 10→F g 6 10 12→False:=j35 g 1 12 9 3 6 10 l1_9 l9_12 l1_3 l3_6 l6_10 l10_12
private lemma o1078 (g:Ctx):T g 1 9 12→F g 1 3 6→F g 3 6 11→F g 6 11 12→False:=j35 g 1 12 9 3 6 11 l1_9 l9_12 l1_3 l3_6 l6_11 l11_12
private lemma o1079 (g:Ctx):T g 1 9 12→F g 1 3 7→F g 3 7 11→F g 7 11 12→False:=j35 g 1 12 9 3 7 11 l1_9 l9_12 l1_3 l3_7 l7_11 l11_12
private lemma o1080 (g:Ctx):T g 1 9 12→F g 1 3 10→F g 3 10 11→F g 10 11 12→False:=j35 g 1 12 9 3 10 11 l1_9 l9_12 l1_3 l3_10 l10_11 l11_12
private lemma o1081 (g:Ctx):T g 1 9 12→F g 1 4 6→F g 4 6 11→F g 6 11 12→False:=j35 g 1 12 9 4 6 11 l1_9 l9_12 l1_4 l4_6 l6_11 l11_12
private lemma o1082 (g:Ctx):T g 1 9 12→F g 1 4 7→F g 4 7 11→F g 7 11 12→False:=j35 g 1 12 9 4 7 11 l1_9 l9_12 l1_4 l4_7 l7_11 l11_12
private lemma o1083 (g:Ctx):T g 1 9 12→F g 1 4 10→F g 4 10 11→F g 10 11 12→False:=j35 g 1 12 9 4 10 11 l1_9 l9_12 l1_4 l4_10 l10_11 l11_12
private lemma o1084 (g:Ctx):T g 1 10 12→F g 1 4 7→F g 4 7 11→F g 7 11 12→False:=j35 g 1 12 10 4 7 11 l1_10 l10_12 l1_4 l4_7 l7_11 l11_12
private lemma o1085 (g:Ctx):T g 1 3 9→T g 3 9 13→F g 1 9 11→F g 9 11 13→False:=j44 g 1 13 3 9 9 11 l1_3 l3_9 l9_13 l1_9 l9_11 l11_13
private lemma o1086 (g:Ctx):T g 1 4 11→T g 4 11 13→F g 1 3 7→F g 3 7 13→False:=j44 g 1 13 4 11 3 7 l1_4 l4_11 l11_13 l1_3 l3_7 l7_13
private lemma o1087 (g:Ctx):T g 2 4 6→T g 4 6 7→F g 2 3 5→F g 3 5 7→False:=j44 g 2 7 4 6 3 5 l2_4 l4_6 l6_7 l2_3 l3_5 l5_7
private lemma o1088 (g:Ctx):T g 2 3 4→T g 3 4 9→F g 2 5 7→F g 5 7 9→False:=j44 g 2 9 3 4 5 7 l2_3 l3_4 l4_9 l2_5 l5_7 l7_9
private lemma o1089 (g:Ctx):T g 2 3 4→T g 3 4 9→F g 2 5 8→F g 5 8 9→False:=j44 g 2 9 3 4 5 8 l2_3 l3_4 l4_9 l2_5 l5_8 l8_9
private lemma o1090 (g:Ctx):T g 2 4 9→F g 2 6 7→F g 6 7 8→F g 7 8 9→False:=j35 g 2 9 4 6 7 8 l2_4 l4_9 l2_6 l6_7 l7_8 l8_9
private lemma o1091 (g:Ctx):T g 2 3 4→T g 3 4 10→F g 2 5 7→F g 5 7 10→False:=j44 g 2 10 3 4 5 7 l2_3 l3_4 l4_10 l2_5 l5_7 l7_10
private lemma o1092 (g:Ctx):T g 2 3 4→T g 3 4 10→F g 2 6 9→F g 6 9 10→False:=j44 g 2 10 3 4 6 9 l2_3 l3_4 l4_10 l2_6 l6_9 l9_10
private lemma o1093 (g:Ctx):T g 2 3 4→T g 3 4 10→F g 2 7 8→F g 7 8 10→False:=j44 g 2 10 3 4 7 8 l2_3 l3_4 l4_10 l2_7 l7_8 l8_10
private lemma o1094 (g:Ctx):T g 2 3 6→T g 3 6 10→F g 2 4 5→F g 4 5 10→False:=j44 g 2 10 3 6 4 5 l2_3 l3_6 l6_10 l2_4 l4_5 l5_10
private lemma o1095 (g:Ctx):T g 2 3 6→T g 3 6 10→F g 2 5 7→F g 5 7 10→False:=j44 g 2 10 3 6 5 7 l2_3 l3_6 l6_10 l2_5 l5_7 l7_10
private lemma o1096 (g:Ctx):T g 2 3 6→T g 3 6 10→F g 2 5 8→F g 5 8 10→False:=j44 g 2 10 3 6 5 8 l2_3 l3_6 l6_10 l2_5 l5_8 l8_10
private lemma o1097 (g:Ctx):T g 2 3 6→T g 3 6 10→F g 2 7 8→F g 7 8 10→False:=j44 g 2 10 3 6 7 8 l2_3 l3_6 l6_10 l2_7 l7_8 l8_10
private lemma o1098 (g:Ctx):T g 2 3 7→T g 3 7 10→F g 2 5 8→F g 5 8 10→False:=j44 g 2 10 3 7 5 8 l2_3 l3_7 l7_10 l2_5 l5_8 l8_10
private lemma o1099 (g:Ctx):T g 2 3 9→T g 3 9 10→F g 2 4 6→F g 4 6 10→False:=j44 g 2 10 3 9 4 6 l2_3 l3_9 l9_10 l2_4 l4_6 l6_10
private lemma o1100 (g:Ctx):T g 2 3 9→T g 3 9 10→F g 2 5 7→F g 5 7 10→False:=j44 g 2 10 3 9 5 7 l2_3 l3_9 l9_10 l2_5 l5_7 l7_10
private lemma o1101 (g:Ctx):T g 2 3 9→T g 3 9 10→F g 2 5 8→F g 5 8 10→False:=j44 g 2 10 3 9 5 8 l2_3 l3_9 l9_10 l2_5 l5_8 l8_10
private lemma o1102 (g:Ctx):T g 2 4 6→T g 4 6 10→F g 2 3 5→F g 3 5 10→False:=j44 g 2 10 4 6 3 5 l2_4 l4_6 l6_10 l2_3 l3_5 l5_10
private lemma o1103 (g:Ctx):T g 2 4 6→T g 4 6 10→F g 2 5 7→F g 5 7 10→False:=j44 g 2 10 4 6 5 7 l2_4 l4_6 l6_10 l2_5 l5_7 l7_10
private lemma o1104 (g:Ctx):T g 2 4 6→T g 4 6 10→F g 2 5 8→F g 5 8 10→False:=j44 g 2 10 4 6 5 8 l2_4 l4_6 l6_10 l2_5 l5_8 l8_10
private lemma o1105 (g:Ctx):T g 2 4 6→T g 4 6 10→F g 2 7 8→F g 7 8 10→False:=j44 g 2 10 4 6 7 8 l2_4 l4_6 l6_10 l2_7 l7_8 l8_10
private lemma o1106 (g:Ctx):T g 2 4 7→T g 4 7 10→F g 2 5 8→F g 5 8 10→False:=j44 g 2 10 4 7 5 8 l2_4 l4_7 l7_10 l2_5 l5_8 l8_10
private lemma o1107 (g:Ctx):T g 2 4 9→T g 4 9 10→F g 2 5 8→F g 5 8 10→False:=j44 g 2 10 4 9 5 8 l2_4 l4_9 l9_10 l2_5 l5_8 l8_10
private lemma o1108 (g:Ctx):T g 2 6 7→T g 6 7 10→F g 2 5 8→F g 5 8 10→False:=j44 g 2 10 6 7 5 8 l2_6 l6_7 l7_10 l2_5 l5_8 l8_10
private lemma o1109 (g:Ctx):T g 2 6 9→T g 6 9 10→F g 2 5 7→F g 5 7 10→False:=j44 g 2 10 6 9 5 7 l2_6 l6_9 l9_10 l2_5 l5_7 l7_10
private lemma o1110 (g:Ctx):T g 2 6 9→T g 6 9 10→F g 2 5 8→F g 5 8 10→False:=j44 g 2 10 6 9 5 8 l2_6 l6_9 l9_10 l2_5 l5_8 l8_10
private lemma o1111 (g:Ctx):T g 2 3 10→F g 2 4 6→F g 4 6 9→F g 6 9 10→False:=j35 g 2 10 3 4 6 9 l2_3 l3_10 l2_4 l4_6 l6_9 l9_10
private lemma o1112 (g:Ctx):T g 2 3 4→T g 3 4 11→F g 2 5 7→F g 5 7 11→False:=j44 g 2 11 3 4 5 7 l2_3 l3_4 l4_11 l2_5 l5_7 l7_11
private lemma o1113 (g:Ctx):T g 2 3 4→T g 3 4 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 3 4 5 8 l2_3 l3_4 l4_11 l2_5 l5_8 l8_11
private lemma o1114 (g:Ctx):T g 2 3 6→T g 3 6 11→F g 2 5 7→F g 5 7 11→False:=j44 g 2 11 3 6 5 7 l2_3 l3_6 l6_11 l2_5 l5_7 l7_11
private lemma o1115 (g:Ctx):T g 2 3 6→T g 3 6 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 3 6 5 8 l2_3 l3_6 l6_11 l2_5 l5_8 l8_11
private lemma o1116 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 4 5→F g 4 5 11→False:=j44 g 2 11 3 9 4 5 l2_3 l3_9 l9_11 l2_4 l4_5 l5_11
private lemma o1117 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 4 6→F g 4 6 11→False:=j44 g 2 11 3 9 4 6 l2_3 l3_9 l9_11 l2_4 l4_6 l6_11
private lemma o1118 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 5 7→F g 5 7 11→False:=j44 g 2 11 3 9 5 7 l2_3 l3_9 l9_11 l2_5 l5_7 l7_11
private lemma o1119 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 3 9 5 8 l2_3 l3_9 l9_11 l2_5 l5_8 l8_11
private lemma o1120 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 5 10→F g 5 10 11→False:=j44 g 2 11 3 9 5 10 l2_3 l3_9 l9_11 l2_5 l5_10 l10_11
private lemma o1121 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 3 9 7 8 l2_3 l3_9 l9_11 l2_7 l7_8 l8_11
private lemma o1122 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 7 10→F g 7 10 11→False:=j44 g 2 11 3 9 7 10 l2_3 l3_9 l9_11 l2_7 l7_10 l10_11
private lemma o1123 (g:Ctx):T g 2 3 10→T g 3 10 11→F g 2 5 7→F g 5 7 11→False:=j44 g 2 11 3 10 5 7 l2_3 l3_10 l10_11 l2_5 l5_7 l7_11
private lemma o1124 (g:Ctx):T g 2 4 6→T g 4 6 11→F g 2 5 7→F g 5 7 11→False:=j44 g 2 11 4 6 5 7 l2_4 l4_6 l6_11 l2_5 l5_7 l7_11
private lemma o1125 (g:Ctx):T g 2 4 6→T g 4 6 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 4 6 5 8 l2_4 l4_6 l6_11 l2_5 l5_8 l8_11
private lemma o1126 (g:Ctx):T g 2 4 6→T g 4 6 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 4 6 7 8 l2_4 l4_6 l6_11 l2_7 l7_8 l8_11
private lemma o1127 (g:Ctx):T g 2 4 6→T g 4 6 11→F g 2 8 10→F g 8 10 11→False:=j44 g 2 11 4 6 8 10 l2_4 l4_6 l6_11 l2_8 l8_10 l10_11
private lemma o1128 (g:Ctx):T g 2 4 7→T g 4 7 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 4 7 5 8 l2_4 l4_7 l7_11 l2_5 l5_8 l8_11
private lemma o1129 (g:Ctx):T g 2 4 9→T g 4 9 11→F g 2 3 7→F g 3 7 11→False:=j44 g 2 11 4 9 3 7 l2_4 l4_9 l9_11 l2_3 l3_7 l7_11
private lemma o1130 (g:Ctx):T g 2 4 9→T g 4 9 11→F g 2 5 7→F g 5 7 11→False:=j44 g 2 11 4 9 5 7 l2_4 l4_9 l9_11 l2_5 l5_7 l7_11
private lemma o1131 (g:Ctx):T g 2 4 9→T g 4 9 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 4 9 5 8 l2_4 l4_9 l9_11 l2_5 l5_8 l8_11
private lemma o1132 (g:Ctx):T g 2 4 10→T g 4 10 11→F g 2 5 7→F g 5 7 11→False:=j44 g 2 11 4 10 5 7 l2_4 l4_10 l10_11 l2_5 l5_7 l7_11
private lemma o1133 (g:Ctx):T g 2 4 10→T g 4 10 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 4 10 5 8 l2_4 l4_10 l10_11 l2_5 l5_8 l8_11
private lemma o1134 (g:Ctx):T g 2 6 9→T g 6 9 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 6 9 5 8 l2_6 l6_9 l9_11 l2_5 l5_8 l8_11
private lemma o1135 (g:Ctx):T g 2 6 9→T g 6 9 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 6 9 7 8 l2_6 l6_9 l9_11 l2_7 l7_8 l8_11
private lemma o1136 (g:Ctx):T g 2 9 11→F g 2 4 5→F g 4 5 8→F g 5 8 11→False:=j35 g 2 11 9 4 5 8 l2_9 l9_11 l2_4 l4_5 l5_8 l8_11
private lemma o1137 (g:Ctx):T g 2 9 11→F g 2 5 8→F g 5 8 10→F g 8 10 11→False:=j35 g 2 11 9 5 8 10 l2_9 l9_11 l2_5 l5_8 l8_10 l10_11
private lemma o1138 (g:Ctx):T g 2 9 11→F g 2 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 2 11 9 6 7 8 l2_9 l9_11 l2_6 l6_7 l7_8 l8_11
private lemma o1139 (g:Ctx):T g 2 3 9→T g 3 9 12→F g 2 7 10→F g 7 10 12→False:=j44 g 2 12 3 9 7 10 l2_3 l3_9 l9_12 l2_7 l7_10 l10_12
private lemma o1140 (g:Ctx):T g 2 3 9→T g 3 9 12→F g 2 7 11→F g 7 11 12→False:=j44 g 2 12 3 9 7 11 l2_3 l3_9 l9_12 l2_7 l7_11 l11_12
private lemma o1141 (g:Ctx):T g 2 3 10→T g 3 10 12→F g 2 7 11→F g 7 11 12→False:=j44 g 2 12 3 10 7 11 l2_3 l3_10 l10_12 l2_7 l7_11 l11_12
private lemma o1142 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 5 7→F g 5 7 12→False:=j44 g 2 12 3 11 5 7 l2_3 l3_11 l11_12 l2_5 l5_7 l7_12
private lemma o1143 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 6 10→F g 6 10 12→False:=j44 g 2 12 3 11 6 10 l2_3 l3_11 l11_12 l2_6 l6_10 l10_12
private lemma o1144 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 7 8→F g 7 8 12→False:=j44 g 2 12 3 11 7 8 l2_3 l3_11 l11_12 l2_7 l7_8 l8_12
private lemma o1145 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 7 10→F g 7 10 12→False:=j44 g 2 12 3 11 7 10 l2_3 l3_11 l11_12 l2_7 l7_10 l10_12
private lemma o1146 (g:Ctx):T g 2 4 6→T g 4 6 12→F g 2 5 8→F g 5 8 12→False:=j44 g 2 12 4 6 5 8 l2_4 l4_6 l6_12 l2_5 l5_8 l8_12
private lemma o1147 (g:Ctx):T g 2 4 6→T g 4 6 12→F g 2 5 10→F g 5 10 12→False:=j44 g 2 12 4 6 5 10 l2_4 l4_6 l6_12 l2_5 l5_10 l10_12
private lemma o1148 (g:Ctx):T g 2 4 9→T g 4 9 12→F g 2 5 8→F g 5 8 12→False:=j44 g 2 12 4 9 5 8 l2_4 l4_9 l9_12 l2_5 l5_8 l8_12
private lemma o1149 (g:Ctx):T g 2 4 9→T g 4 9 12→F g 2 7 10→F g 7 10 12→False:=j44 g 2 12 4 9 7 10 l2_4 l4_9 l9_12 l2_7 l7_10 l10_12
private lemma o1150 (g:Ctx):T g 2 4 9→T g 4 9 12→F g 2 7 11→F g 7 11 12→False:=j44 g 2 12 4 9 7 11 l2_4 l4_9 l9_12 l2_7 l7_11 l11_12
private lemma o1151 (g:Ctx):T g 2 4 10→T g 4 10 12→F g 2 7 11→F g 7 11 12→False:=j44 g 2 12 4 10 7 11 l2_4 l4_10 l10_12 l2_7 l7_11 l11_12
private lemma o1152 (g:Ctx):T g 2 6 9→T g 6 9 12→F g 2 5 8→F g 5 8 12→False:=j44 g 2 12 6 9 5 8 l2_6 l6_9 l9_12 l2_5 l5_8 l8_12
private lemma o1153 (g:Ctx):T g 2 6 9→T g 6 9 12→F g 2 7 11→F g 7 11 12→False:=j44 g 2 12 6 9 7 11 l2_6 l6_9 l9_12 l2_7 l7_11 l11_12
private lemma o1154 (g:Ctx):T g 2 7 10→T g 7 10 12→F g 2 5 8→F g 5 8 12→False:=j44 g 2 12 7 10 5 8 l2_7 l7_10 l10_12 l2_5 l5_8 l8_12
private lemma o1155 (g:Ctx):T g 2 3 12→F g 2 4 6→F g 4 6 11→F g 6 11 12→False:=j35 g 2 12 3 4 6 11 l2_3 l3_12 l2_4 l4_6 l6_11 l11_12
private lemma o1156 (g:Ctx):T g 2 3 12→F g 2 4 10→F g 4 10 11→F g 10 11 12→False:=j35 g 2 12 3 4 10 11 l2_3 l3_12 l2_4 l4_10 l10_11 l11_12
private lemma o1157 (g:Ctx):T g 2 3 12→F g 2 6 10→F g 6 10 11→F g 10 11 12→False:=j35 g 2 12 3 6 10 11 l2_3 l3_12 l2_6 l6_10 l10_11 l11_12
private lemma o1158 (g:Ctx):T g 2 4 6→T g 4 6 13→F g 2 5 10→F g 5 10 13→False:=j44 g 2 13 4 6 5 10 l2_4 l4_6 l6_13 l2_5 l5_10 l10_13
private lemma o1159 (g:Ctx):T g 2 4 11→T g 4 11 13→F g 2 5 8→F g 5 8 13→False:=j44 g 2 13 4 11 5 8 l2_4 l4_11 l11_13 l2_5 l5_8 l8_13
private lemma o1160 (g:Ctx):T g 2 4 11→T g 4 11 13→F g 2 5 10→F g 5 10 13→False:=j44 g 2 13 4 11 5 10 l2_4 l4_11 l11_13 l2_5 l5_10 l10_13
private lemma o1161 (g:Ctx):T g 2 6 8→T g 6 8 13→F g 2 5 10→F g 5 10 13→False:=j44 g 2 13 6 8 5 10 l2_6 l6_8 l8_13 l2_5 l5_10 l10_13
private lemma o1162 (g:Ctx):T g 2 6 10→T g 6 10 13→F g 2 5 8→F g 5 8 13→False:=j44 g 2 13 6 10 5 8 l2_6 l6_10 l10_13 l2_5 l5_8 l8_13
private lemma o1163 (g:Ctx):T g 2 6 11→T g 6 11 13→F g 2 5 10→F g 5 10 13→False:=j44 g 2 13 6 11 5 10 l2_6 l6_11 l11_13 l2_5 l5_10 l10_13
private lemma o1164 (g:Ctx):T g 2 3 14→F g 2 4 6→F g 4 6 9→F g 6 9 14→False:=j35 g 2 14 3 4 6 9 l2_3 l3_14 l2_4 l4_6 l6_9 l9_14
private lemma o1165 (g:Ctx):T g 2 3 14→F g 2 6 11→F g 6 11 12→F g 11 12 14→False:=j35 g 2 14 3 6 11 12 l2_3 l3_14 l2_6 l6_11 l11_12 l12_14
private lemma o1166 (g:Ctx):T g 2 3 14→F g 2 6 11→F g 6 11 13→F g 11 13 14→False:=j35 g 2 14 3 6 11 13 l2_3 l3_14 l2_6 l6_11 l11_13 l13_14
private lemma o1167 (g:Ctx):T g 3 4 9→F g 3 6 7→F g 6 7 8→F g 7 8 9→False:=j35 g 3 9 4 6 7 8 l3_4 l4_9 l3_6 l6_7 l7_8 l8_9
private lemma o1168 (g:Ctx):T g 3 6 9→F g 3 4 5→F g 4 5 7→F g 5 7 9→False:=j35 g 3 9 6 4 5 7 l3_6 l6_9 l3_4 l4_5 l5_7 l7_9
private lemma o1169 (g:Ctx):T g 3 4 6→T g 4 6 10→F g 3 5 7→F g 5 7 10→False:=j44 g 3 10 4 6 5 7 l3_4 l4_6 l6_10 l3_5 l5_7 l7_10
private lemma o1170 (g:Ctx):T g 3 4 6→T g 4 6 10→F g 3 5 8→F g 5 8 10→False:=j44 g 3 10 4 6 5 8 l3_4 l4_6 l6_10 l3_5 l5_8 l8_10
private lemma o1171 (g:Ctx):T g 3 4 7→T g 4 7 10→F g 3 5 8→F g 5 8 10→False:=j44 g 3 10 4 7 5 8 l3_4 l4_7 l7_10 l3_5 l5_8 l8_10
private lemma o1172 (g:Ctx):T g 3 4 9→T g 4 9 10→F g 3 5 7→F g 5 7 10→False:=j44 g 3 10 4 9 5 7 l3_4 l4_9 l9_10 l3_5 l5_7 l7_10
private lemma o1173 (g:Ctx):T g 3 4 9→T g 4 9 10→F g 3 5 8→F g 5 8 10→False:=j44 g 3 10 4 9 5 8 l3_4 l4_9 l9_10 l3_5 l5_8 l8_10
private lemma o1174 (g:Ctx):T g 3 6 9→T g 6 9 10→F g 3 4 5→F g 4 5 10→False:=j44 g 3 10 6 9 4 5 l3_6 l6_9 l9_10 l3_4 l4_5 l5_10
private lemma o1175 (g:Ctx):T g 3 6 9→T g 6 9 10→F g 3 4 7→F g 4 7 10→False:=j44 g 3 10 6 9 4 7 l3_6 l6_9 l9_10 l3_4 l4_7 l7_10
private lemma o1176 (g:Ctx):T g 3 6 9→T g 6 9 10→F g 3 5 7→F g 5 7 10→False:=j44 g 3 10 6 9 5 7 l3_6 l6_9 l9_10 l3_5 l5_7 l7_10
private lemma o1177 (g:Ctx):T g 3 6 9→T g 6 9 10→F g 3 5 8→F g 5 8 10→False:=j44 g 3 10 6 9 5 8 l3_6 l6_9 l9_10 l3_5 l5_8 l8_10
private lemma o1178 (g:Ctx):T g 3 4 10→F g 3 5 7→F g 5 7 9→F g 7 9 10→False:=j35 g 3 10 4 5 7 9 l3_4 l4_10 l3_5 l5_7 l7_9 l9_10
private lemma o1179 (g:Ctx):T g 3 6 10→F g 3 4 5→F g 4 5 7→F g 5 7 10→False:=j35 g 3 10 6 4 5 7 l3_6 l6_10 l3_4 l4_5 l5_7 l7_10
private lemma o1180 (g:Ctx):T g 3 6 10→F g 3 4 7→F g 4 7 9→F g 7 9 10→False:=j35 g 3 10 6 4 7 9 l3_6 l6_10 l3_4 l4_7 l7_9 l9_10
private lemma o1181 (g:Ctx):T g 3 6 10→F g 3 5 7→F g 5 7 9→F g 7 9 10→False:=j35 g 3 10 6 5 7 9 l3_6 l6_10 l3_5 l5_7 l7_9 l9_10
private lemma o1182 (g:Ctx):T g 3 9 10→F g 3 4 5→F g 4 5 7→F g 5 7 10→False:=j35 g 3 10 9 4 5 7 l3_9 l9_10 l3_4 l4_5 l5_7 l7_10
private lemma o1183 (g:Ctx):T g 3 9 10→F g 3 4 5→F g 4 5 8→F g 5 8 10→False:=j35 g 3 10 9 4 5 8 l3_9 l9_10 l3_4 l4_5 l5_8 l8_10
private lemma o1184 (g:Ctx):T g 3 9 10→F g 3 4 6→F g 4 6 9→F g 6 9 10→False:=j35 g 3 10 9 4 6 9 l3_9 l9_10 l3_4 l4_6 l6_9 l9_10
private lemma o1185 (g:Ctx):T g 3 9 10→F g 3 4 7→F g 4 7 8→F g 7 8 10→False:=j35 g 3 10 9 4 7 8 l3_9 l9_10 l3_4 l4_7 l7_8 l8_10
private lemma o1186 (g:Ctx):T g 3 9 10→F g 3 6 7→F g 6 7 8→F g 7 8 10→False:=j35 g 3 10 9 6 7 8 l3_9 l9_10 l3_6 l6_7 l7_8 l8_10
private lemma o1187 (g:Ctx):T g 3 4 6→T g 4 6 11→F g 3 5 7→F g 5 7 11→False:=j44 g 3 11 4 6 5 7 l3_4 l4_6 l6_11 l3_5 l5_7 l7_11
private lemma o1188 (g:Ctx):T g 3 4 6→T g 4 6 11→F g 3 5 8→F g 5 8 11→False:=j44 g 3 11 4 6 5 8 l3_4 l4_6 l6_11 l3_5 l5_8 l8_11
private lemma o1189 (g:Ctx):T g 3 4 7→T g 4 7 11→F g 3 7 8→F g 7 8 11→False:=j44 g 3 11 4 7 7 8 l3_4 l4_7 l7_11 l3_7 l7_8 l8_11
private lemma o1190 (g:Ctx):T g 3 4 9→T g 4 9 11→F g 3 5 7→F g 5 7 11→False:=j44 g 3 11 4 9 5 7 l3_4 l4_9 l9_11 l3_5 l5_7 l7_11
private lemma o1191 (g:Ctx):T g 3 4 9→T g 4 9 11→F g 3 5 8→F g 5 8 11→False:=j44 g 3 11 4 9 5 8 l3_4 l4_9 l9_11 l3_5 l5_8 l8_11
private lemma o1192 (g:Ctx):T g 3 4 9→T g 4 9 11→F g 3 5 10→F g 5 10 11→False:=j44 g 3 11 4 9 5 10 l3_4 l4_9 l9_11 l3_5 l5_10 l10_11
private lemma o1193 (g:Ctx):T g 3 4 9→T g 4 9 11→F g 3 7 8→F g 7 8 11→False:=j44 g 3 11 4 9 7 8 l3_4 l4_9 l9_11 l3_7 l7_8 l8_11
private lemma o1194 (g:Ctx):T g 3 4 9→T g 4 9 11→F g 3 7 10→F g 7 10 11→False:=j44 g 3 11 4 9 7 10 l3_4 l4_9 l9_11 l3_7 l7_10 l10_11
private lemma o1195 (g:Ctx):T g 3 4 10→T g 4 10 11→F g 3 5 7→F g 5 7 11→False:=j44 g 3 11 4 10 5 7 l3_4 l4_10 l10_11 l3_5 l5_7 l7_11
private lemma o1196 (g:Ctx):T g 3 4 10→T g 4 10 11→F g 3 5 8→F g 5 8 11→False:=j44 g 3 11 4 10 5 8 l3_4 l4_10 l10_11 l3_5 l5_8 l8_11
private lemma o1197 (g:Ctx):T g 3 5 10→T g 5 10 11→F g 3 4 7→F g 4 7 11→False:=j44 g 3 11 5 10 4 7 l3_5 l5_10 l10_11 l3_4 l4_7 l7_11
private lemma o1198 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 4 5→F g 4 5 11→False:=j44 g 3 11 6 9 4 5 l3_6 l6_9 l9_11 l3_4 l4_5 l5_11
private lemma o1199 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 4 6→F g 4 6 11→False:=j44 g 3 11 6 9 4 6 l3_6 l6_9 l9_11 l3_4 l4_6 l6_11
private lemma o1200 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 4 7→F g 4 7 11→False:=j44 g 3 11 6 9 4 7 l3_6 l6_9 l9_11 l3_4 l4_7 l7_11
private lemma o1201 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 4 9→F g 4 9 11→False:=j44 g 3 11 6 9 4 9 l3_6 l6_9 l9_11 l3_4 l4_9 l9_11
private lemma o1202 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 5 7→F g 5 7 11→False:=j44 g 3 11 6 9 5 7 l3_6 l6_9 l9_11 l3_5 l5_7 l7_11
private lemma o1203 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 5 8→F g 5 8 11→False:=j44 g 3 11 6 9 5 8 l3_6 l6_9 l9_11 l3_5 l5_8 l8_11
private lemma o1204 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 7 8→F g 7 8 11→False:=j44 g 3 11 6 9 7 8 l3_6 l6_9 l9_11 l3_7 l7_8 l8_11
private lemma o1205 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 7 10→F g 7 10 11→False:=j44 g 3 11 6 9 7 10 l3_6 l6_9 l9_11 l3_7 l7_10 l10_11
private lemma o1206 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 8 10→F g 8 10 11→False:=j44 g 3 11 6 9 8 10 l3_6 l6_9 l9_11 l3_8 l8_10 l10_11
private lemma o1207 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 9 10→F g 9 10 11→False:=j44 g 3 11 6 9 9 10 l3_6 l6_9 l9_11 l3_9 l9_10 l10_11
private lemma o1208 (g:Ctx):T g 3 6 10→T g 6 10 11→F g 3 4 7→F g 4 7 11→False:=j44 g 3 11 6 10 4 7 l3_6 l6_10 l10_11 l3_4 l4_7 l7_11
private lemma o1209 (g:Ctx):T g 3 7 9→T g 7 9 11→F g 3 5 8→F g 5 8 11→False:=j44 g 3 11 7 9 5 8 l3_7 l7_9 l9_11 l3_5 l5_8 l8_11
private lemma o1210 (g:Ctx):T g 3 9 10→T g 9 10 11→F g 3 4 6→F g 4 6 11→False:=j44 g 3 11 9 10 4 6 l3_9 l9_10 l10_11 l3_4 l4_6 l6_11
private lemma o1211 (g:Ctx):T g 3 4 11→F g 3 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 3 11 4 6 7 8 l3_4 l4_11 l3_6 l6_7 l7_8 l8_11
private lemma o1212 (g:Ctx):T g 3 4 11→F g 3 7 8→F g 7 8 10→F g 8 10 11→False:=j35 g 3 11 4 7 8 10 l3_4 l4_11 l3_7 l7_8 l8_10 l10_11
private lemma o1213 (g:Ctx):T g 3 6 11→F g 3 4 7→F g 4 7 8→F g 7 8 11→False:=j35 g 3 11 6 4 7 8 l3_6 l6_11 l3_4 l4_7 l7_8 l8_11
private lemma o1214 (g:Ctx):T g 3 6 11→F g 3 7 8→F g 7 8 10→F g 8 10 11→False:=j35 g 3 11 6 7 8 10 l3_6 l6_11 l3_7 l7_8 l8_10 l10_11
private lemma o1215 (g:Ctx):T g 3 9 11→F g 3 4 5→F g 4 5 7→F g 5 7 11→False:=j35 g 3 11 9 4 5 7 l3_9 l9_11 l3_4 l4_5 l5_7 l7_11
private lemma o1216 (g:Ctx):T g 3 9 11→F g 3 4 5→F g 4 5 8→F g 5 8 11→False:=j35 g 3 11 9 4 5 8 l3_9 l9_11 l3_4 l4_5 l5_8 l8_11
private lemma o1217 (g:Ctx):T g 3 9 11→F g 3 4 6→F g 4 6 8→F g 6 8 11→False:=j35 g 3 11 9 4 6 8 l3_9 l9_11 l3_4 l4_6 l6_8 l8_11
private lemma o1218 (g:Ctx):T g 3 9 11→F g 3 4 6→F g 4 6 10→F g 6 10 11→False:=j35 g 3 11 9 4 6 10 l3_9 l9_11 l3_4 l4_6 l6_10 l10_11
private lemma o1219 (g:Ctx):T g 3 9 11→F g 3 4 7→F g 4 7 8→F g 7 8 11→False:=j35 g 3 11 9 4 7 8 l3_9 l9_11 l3_4 l4_7 l7_8 l8_11
private lemma o1220 (g:Ctx):T g 3 9 11→F g 3 4 7→F g 4 7 10→F g 7 10 11→False:=j35 g 3 11 9 4 7 10 l3_9 l9_11 l3_4 l4_7 l7_10 l10_11
private lemma o1221 (g:Ctx):T g 3 9 11→F g 3 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 3 11 9 6 7 8 l3_9 l9_11 l3_6 l6_7 l7_8 l8_11
private lemma o1222 (g:Ctx):T g 3 9 11→F g 3 7 8→F g 7 8 10→F g 8 10 11→False:=j35 g 3 11 9 7 8 10 l3_9 l9_11 l3_7 l7_8 l8_10 l10_11
private lemma o1223 (g:Ctx):T g 3 10 11→F g 3 4 5→F g 4 5 7→F g 5 7 11→False:=j35 g 3 11 10 4 5 7 l3_10 l10_11 l3_4 l4_5 l5_7 l7_11
private lemma o1224 (g:Ctx):T g 3 10 11→F g 3 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 3 11 10 6 7 8 l3_10 l10_11 l3_6 l6_7 l7_8 l8_11
private lemma o1225 (g:Ctx):T g 3 4 8→T g 4 8 12→F g 3 7 10→F g 7 10 12→False:=j44 g 3 12 4 8 7 10 l3_4 l4_8 l8_12 l3_7 l7_10 l10_12
private lemma o1226 (g:Ctx):T g 3 4 9→T g 4 9 12→F g 3 5 7→F g 5 7 12→False:=j44 g 3 12 4 9 5 7 l3_4 l4_9 l9_12 l3_5 l5_7 l7_12
private lemma o1227 (g:Ctx):T g 3 4 9→T g 4 9 12→F g 3 5 8→F g 5 8 12→False:=j44 g 3 12 4 9 5 8 l3_4 l4_9 l9_12 l3_5 l5_8 l8_12
private lemma o1228 (g:Ctx):T g 3 4 9→T g 4 9 12→F g 3 5 10→F g 5 10 12→False:=j44 g 3 12 4 9 5 10 l3_4 l4_9 l9_12 l3_5 l5_10 l10_12
private lemma o1229 (g:Ctx):T g 3 4 9→T g 4 9 12→F g 3 5 11→F g 5 11 12→False:=j44 g 3 12 4 9 5 11 l3_4 l4_9 l9_12 l3_5 l5_11 l11_12
private lemma o1230 (g:Ctx):T g 3 4 9→T g 4 9 12→F g 3 6 11→F g 6 11 12→False:=j44 g 3 12 4 9 6 11 l3_4 l4_9 l9_12 l3_6 l6_11 l11_12
private lemma o1231 (g:Ctx):T g 3 4 9→T g 4 9 12→F g 3 7 8→F g 7 8 12→False:=j44 g 3 12 4 9 7 8 l3_4 l4_9 l9_12 l3_7 l7_8 l8_12
private lemma o1232 (g:Ctx):T g 3 4 9→T g 4 9 12→F g 3 7 10→F g 7 10 12→False:=j44 g 3 12 4 9 7 10 l3_4 l4_9 l9_12 l3_7 l7_10 l10_12
private lemma o1233 (g:Ctx):T g 3 4 9→T g 4 9 12→F g 3 7 11→F g 7 11 12→False:=j44 g 3 12 4 9 7 11 l3_4 l4_9 l9_12 l3_7 l7_11 l11_12
private lemma o1234 (g:Ctx):T g 3 4 9→T g 4 9 12→F g 3 9 11→F g 9 11 12→False:=j44 g 3 12 4 9 9 11 l3_4 l4_9 l9_12 l3_9 l9_11 l11_12
private lemma o1235 (g:Ctx):T g 3 4 11→T g 4 11 12→F g 3 5 7→F g 5 7 12→False:=j44 g 3 12 4 11 5 7 l3_4 l4_11 l11_12 l3_5 l5_7 l7_12
private lemma o1236 (g:Ctx):T g 3 4 11→T g 4 11 12→F g 3 5 8→F g 5 8 12→False:=j44 g 3 12 4 11 5 8 l3_4 l4_11 l11_12 l3_5 l5_8 l8_12
private lemma o1237 (g:Ctx):T g 3 4 11→T g 4 11 12→F g 3 5 10→F g 5 10 12→False:=j44 g 3 12 4 11 5 10 l3_4 l4_11 l11_12 l3_5 l5_10 l10_12
private lemma o1238 (g:Ctx):T g 3 4 11→T g 4 11 12→F g 3 7 8→F g 7 8 12→False:=j44 g 3 12 4 11 7 8 l3_4 l4_11 l11_12 l3_7 l7_8 l8_12
private lemma o1239 (g:Ctx):T g 3 4 11→T g 4 11 12→F g 3 7 10→F g 7 10 12→False:=j44 g 3 12 4 11 7 10 l3_4 l4_11 l11_12 l3_7 l7_10 l10_12
private lemma o1240 (g:Ctx):T g 3 5 11→T g 5 11 12→F g 3 4 7→F g 4 7 12→False:=j44 g 3 12 5 11 4 7 l3_5 l5_11 l11_12 l3_4 l4_7 l7_12
private lemma o1241 (g:Ctx):T g 3 6 9→T g 6 9 12→F g 3 4 7→F g 4 7 12→False:=j44 g 3 12 6 9 4 7 l3_6 l6_9 l9_12 l3_4 l4_7 l7_12
private lemma o1242 (g:Ctx):T g 3 6 9→T g 6 9 12→F g 3 5 7→F g 5 7 12→False:=j44 g 3 12 6 9 5 7 l3_6 l6_9 l9_12 l3_5 l5_7 l7_12
private lemma o1243 (g:Ctx):T g 3 6 9→T g 6 9 12→F g 3 5 11→F g 5 11 12→False:=j44 g 3 12 6 9 5 11 l3_6 l6_9 l9_12 l3_5 l5_11 l11_12
private lemma o1244 (g:Ctx):T g 3 6 9→T g 6 9 12→F g 3 7 11→F g 7 11 12→False:=j44 g 3 12 6 9 7 11 l3_6 l6_9 l9_12 l3_7 l7_11 l11_12
private lemma o1245 (g:Ctx):T g 3 6 9→T g 6 9 12→F g 3 9 11→F g 9 11 12→False:=j44 g 3 12 6 9 9 11 l3_6 l6_9 l9_12 l3_9 l9_11 l11_12
private lemma o1246 (g:Ctx):T g 3 6 9→T g 6 9 12→F g 3 10 11→F g 10 11 12→False:=j44 g 3 12 6 9 10 11 l3_6 l6_9 l9_12 l3_10 l10_11 l11_12
private lemma o1247 (g:Ctx):T g 3 6 11→T g 6 11 12→F g 3 4 7→F g 4 7 12→False:=j44 g 3 12 6 11 4 7 l3_6 l6_11 l11_12 l3_4 l4_7 l7_12
private lemma o1248 (g:Ctx):T g 3 6 11→T g 6 11 12→F g 3 5 7→F g 5 7 12→False:=j44 g 3 12 6 11 5 7 l3_6 l6_11 l11_12 l3_5 l5_7 l7_12
private lemma o1249 (g:Ctx):T g 3 9 10→T g 9 10 12→F g 3 7 11→F g 7 11 12→False:=j44 g 3 12 9 10 7 11 l3_9 l9_10 l10_12 l3_7 l7_11 l11_12
private lemma o1250 (g:Ctx):T g 3 4 12→F g 3 6 10→F g 6 10 11→F g 10 11 12→False:=j35 g 3 12 4 6 10 11 l3_4 l4_12 l3_6 l6_10 l10_11 l11_12
private lemma o1251 (g:Ctx):T g 3 6 12→F g 3 4 10→F g 4 10 11→F g 10 11 12→False:=j35 g 3 12 6 4 10 11 l3_6 l6_12 l3_4 l4_10 l10_11 l11_12
private lemma o1252 (g:Ctx):T g 3 9 12→F g 3 4 6→F g 4 6 10→F g 6 10 12→False:=j35 g 3 12 9 4 6 10 l3_9 l9_12 l3_4 l4_6 l6_10 l10_12
private lemma o1253 (g:Ctx):T g 3 9 12→F g 3 4 6→F g 4 6 11→F g 6 11 12→False:=j35 g 3 12 9 4 6 11 l3_9 l9_12 l3_4 l4_6 l6_11 l11_12
private lemma o1254 (g:Ctx):T g 3 9 12→F g 3 4 7→F g 4 7 11→F g 7 11 12→False:=j35 g 3 12 9 4 7 11 l3_9 l9_12 l3_4 l4_7 l7_11 l11_12
private lemma o1255 (g:Ctx):T g 3 9 12→F g 3 4 10→F g 4 10 11→F g 10 11 12→False:=j35 g 3 12 9 4 10 11 l3_9 l9_12 l3_4 l4_10 l10_11 l11_12
private lemma o1256 (g:Ctx):T g 3 9 12→F g 3 6 7→F g 6 7 8→F g 7 8 12→False:=j35 g 3 12 9 6 7 8 l3_9 l9_12 l3_6 l6_7 l7_8 l8_12
private lemma o1257 (g:Ctx):T g 3 9 12→F g 3 6 7→F g 6 7 11→F g 7 11 12→False:=j35 g 3 12 9 6 7 11 l3_9 l9_12 l3_6 l6_7 l7_11 l11_12
private lemma o1258 (g:Ctx):T g 3 9 12→F g 3 6 10→F g 6 10 11→F g 10 11 12→False:=j35 g 3 12 9 6 10 11 l3_9 l9_12 l3_6 l6_10 l10_11 l11_12
private lemma o1259 (g:Ctx):T g 3 10 12→F g 3 4 6→F g 4 6 11→F g 6 11 12→False:=j35 g 3 12 10 4 6 11 l3_10 l10_12 l3_4 l4_6 l6_11 l11_12
private lemma o1260 (g:Ctx):T g 3 10 12→F g 3 4 7→F g 4 7 11→F g 7 11 12→False:=j35 g 3 12 10 4 7 11 l3_10 l10_12 l3_4 l4_7 l7_11 l11_12
private lemma o1261 (g:Ctx):T g 3 4 11→T g 4 11 13→F g 3 5 7→F g 5 7 13→False:=j44 g 3 13 4 11 5 7 l3_4 l4_11 l11_13 l3_5 l5_7 l7_13
private lemma o1262 (g:Ctx):T g 3 4 11→T g 4 11 13→F g 3 7 8→F g 7 8 13→False:=j44 g 3 13 4 11 7 8 l3_4 l4_11 l11_13 l3_7 l7_8 l8_13
private lemma o1263 (g:Ctx):T g 3 6 9→T g 6 9 13→F g 3 5 10→F g 5 10 13→False:=j44 g 3 13 6 9 5 10 l3_6 l6_9 l9_13 l3_5 l5_10 l10_13
private lemma o1264 (g:Ctx):T g 3 6 11→T g 6 11 13→F g 3 4 7→F g 4 7 13→False:=j44 g 3 13 6 11 4 7 l3_6 l6_11 l11_13 l3_4 l4_7 l7_13
private lemma o1265 (g:Ctx):T g 3 6 11→T g 6 11 13→F g 3 5 8→F g 5 8 13→False:=j44 g 3 13 6 11 5 8 l3_6 l6_11 l11_13 l3_5 l5_8 l8_13
private lemma o1266 (g:Ctx):T g 3 6 11→T g 6 11 13→F g 3 5 10→F g 5 10 13→False:=j44 g 3 13 6 11 5 10 l3_6 l6_11 l11_13 l3_5 l5_10 l10_13
private lemma o1267 (g:Ctx):T g 3 4 14→F g 3 5 7→F g 5 7 10→F g 7 10 14→False:=j35 g 3 14 4 5 7 10 l3_4 l4_14 l3_5 l5_7 l7_10 l10_14
private lemma o1268 (g:Ctx):T g 3 4 14→F g 3 6 9→F g 6 9 10→F g 9 10 14→False:=j35 g 3 14 4 6 9 10 l3_4 l4_14 l3_6 l6_9 l9_10 l10_14
private lemma o1269 (g:Ctx):T g 3 4 14→F g 3 6 9→F g 6 9 13→F g 9 13 14→False:=j35 g 3 14 4 6 9 13 l3_4 l4_14 l3_6 l6_9 l9_13 l13_14
private lemma o1270 (g:Ctx):T g 3 4 14→F g 3 6 11→F g 6 11 12→F g 11 12 14→False:=j35 g 3 14 4 6 11 12 l3_4 l4_14 l3_6 l6_11 l11_12 l12_14
private lemma o1271 (g:Ctx):T g 3 4 14→F g 3 6 11→F g 6 11 13→F g 11 13 14→False:=j35 g 3 14 4 6 11 13 l3_4 l4_14 l3_6 l6_11 l11_13 l13_14
private lemma o1272 (g:Ctx):T g 3 4 14→F g 3 7 10→F g 7 10 12→F g 10 12 14→False:=j35 g 3 14 4 7 10 12 l3_4 l4_14 l3_7 l7_10 l10_12 l12_14
private lemma o1273 (g:Ctx):T g 3 4 14→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=j35 g 3 14 4 9 11 13 l3_4 l4_14 l3_9 l9_11 l11_13 l13_14
private lemma o1274 (g:Ctx):T g 3 4 14→F g 3 9 12→F g 9 12 13→F g 12 13 14→False:=j35 g 3 14 4 9 12 13 l3_4 l4_14 l3_9 l9_12 l12_13 l13_14
private lemma o1275 (g:Ctx):T g 3 4 14→F g 3 10 11→F g 10 11 13→F g 11 13 14→False:=j35 g 3 14 4 10 11 13 l3_4 l4_14 l3_10 l10_11 l11_13 l13_14
private lemma o1276 (g:Ctx):T g 3 6 14→F g 3 4 7→F g 4 7 9→F g 7 9 14→False:=j35 g 3 14 6 4 7 9 l3_6 l6_14 l3_4 l4_7 l7_9 l9_14
private lemma o1277 (g:Ctx):T g 3 6 14→F g 3 4 7→F g 4 7 10→F g 7 10 14→False:=j35 g 3 14 6 4 7 10 l3_6 l6_14 l3_4 l4_7 l7_10 l10_14
private lemma o1278 (g:Ctx):T g 3 9 14→F g 3 4 6→F g 4 6 9→F g 6 9 14→False:=j35 g 3 14 9 4 6 9 l3_9 l9_14 l3_4 l4_6 l6_9 l9_14
private lemma o1279 (g:Ctx):T g 3 9 14→F g 3 4 6→F g 4 6 11→F g 6 11 14→False:=j35 g 3 14 9 4 6 11 l3_9 l9_14 l3_4 l4_6 l6_11 l11_14
private lemma o1280 (g:Ctx):T g 3 9 14→F g 3 4 6→F g 4 6 13→F g 6 13 14→False:=j35 g 3 14 9 4 6 13 l3_9 l9_14 l3_4 l4_6 l6_13 l13_14
private lemma o1281 (g:Ctx):T g 3 9 14→F g 3 4 11→F g 4 11 12→F g 11 12 14→False:=j35 g 3 14 9 4 11 12 l3_9 l9_14 l3_4 l4_11 l11_12 l12_14
private lemma o1282 (g:Ctx):T g 3 9 14→F g 3 4 11→F g 4 11 13→F g 11 13 14→False:=j35 g 3 14 9 4 11 13 l3_9 l9_14 l3_4 l4_11 l11_13 l13_14
private lemma o1283 (g:Ctx):T g 3 9 14→F g 3 6 10→F g 6 10 13→F g 10 13 14→False:=j35 g 3 14 9 6 10 13 l3_9 l9_14 l3_6 l6_10 l10_13 l13_14
private lemma o1284 (g:Ctx):T g 3 9 14→F g 3 6 11→F g 6 11 12→F g 11 12 14→False:=j35 g 3 14 9 6 11 12 l3_9 l9_14 l3_6 l6_11 l11_12 l12_14
private lemma o1285 (g:Ctx):T g 3 9 14→F g 3 6 11→F g 6 11 13→F g 11 13 14→False:=j35 g 3 14 9 6 11 13 l3_9 l9_14 l3_6 l6_11 l11_13 l13_14
private lemma o1286 (g:Ctx):T g 3 9 14→F g 3 10 11→F g 10 11 13→F g 11 13 14→False:=j35 g 3 14 9 10 11 13 l3_9 l9_14 l3_10 l10_11 l11_13 l13_14
private lemma o1287 (g:Ctx):T g 3 9 14→F g 3 10 12→F g 10 12 13→F g 12 13 14→False:=j35 g 3 14 9 10 12 13 l3_9 l9_14 l3_10 l10_12 l12_13 l13_14
private lemma o1288 (g:Ctx):T g 3 9 14→F g 3 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 3 14 9 11 12 13 l3_9 l9_14 l3_11 l11_12 l12_13 l13_14
private lemma o1289 (g:Ctx):T g 3 10 14→F g 3 6 11→F g 6 11 13→F g 11 13 14→False:=j35 g 3 14 10 6 11 13 l3_10 l10_14 l3_6 l6_11 l11_13 l13_14
private lemma o1290 (g:Ctx):T g 3 10 14→F g 3 9 12→F g 9 12 13→F g 12 13 14→False:=j35 g 3 14 10 9 12 13 l3_10 l10_14 l3_9 l9_12 l12_13 l13_14
private lemma o1291 (g:Ctx):T g 3 12 14→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=j35 g 3 14 12 9 11 13 l3_12 l12_14 l3_9 l9_11 l11_13 l13_14
private lemma o1292 (g:Ctx):T g 3 12 14→F g 3 9 12→F g 9 12 13→F g 12 13 14→False:=j35 g 3 14 12 9 12 13 l3_12 l12_14 l3_9 l9_12 l12_13 l13_14
private lemma o1293 (g:Ctx):T g 3 4 15→F g 3 6 9→F g 6 9 10→F g 9 10 15→False:=j35 g 3 15 4 6 9 10 l3_4 l4_15 l3_6 l6_9 l9_10 l10_15
private lemma o1294 (g:Ctx):T g 3 4 15→F g 3 6 9→F g 6 9 14→F g 9 14 15→False:=j35 g 3 15 4 6 9 14 l3_4 l4_15 l3_6 l6_9 l9_14 l14_15
private lemma o1295 (g:Ctx):T g 3 4 15→F g 3 6 10→F g 6 10 14→F g 10 14 15→False:=j35 g 3 15 4 6 10 14 l3_4 l4_15 l3_6 l6_10 l10_14 l14_15
private lemma o1296 (g:Ctx):T g 3 9 15→F g 3 4 6→F g 4 6 9→F g 6 9 15→False:=j35 g 3 15 9 4 6 9 l3_9 l9_15 l3_4 l4_6 l6_9 l9_15
private lemma o1297 (g:Ctx):T g 3 9 15→F g 3 10 11→F g 10 11 14→F g 11 14 15→False:=j35 g 3 15 9 10 11 14 l3_9 l9_15 l3_10 l10_11 l11_14 l14_15
private lemma o1298 (g:Ctx):T g 3 14 15→F g 3 9 12→F g 9 12 13→F g 12 13 15→False:=j35 g 3 15 14 9 12 13 l3_14 l14_15 l3_9 l9_12 l12_13 l13_15
private lemma o1299 (g:Ctx):T g 4 6 9→F g 4 6 7→F g 6 7 8→F g 7 8 9→False:=j35 g 4 9 6 6 7 8 l4_6 l6_9 l4_6 l6_7 l7_8 l8_9
private lemma o1300 (g:Ctx):T g 4 6 7→T g 6 7 10→F g 4 6 9→F g 6 9 10→False:=j44 g 4 10 6 7 6 9 l4_6 l6_7 l7_10 l4_6 l6_9 l9_10
private lemma o1301 (g:Ctx):T g 4 6 9→T g 6 9 10→F g 4 5 7→F g 5 7 10→False:=j44 g 4 10 6 9 5 7 l4_6 l6_9 l9_10 l4_5 l5_7 l7_10
private lemma o1302 (g:Ctx):T g 4 6 10→F g 4 5 7→F g 5 7 9→F g 7 9 10→False:=j35 g 4 10 6 5 7 9 l4_6 l6_10 l4_5 l5_7 l7_9 l9_10
private lemma o1303 (g:Ctx):T g 4 9 10→F g 4 6 7→F g 6 7 8→F g 7 8 10→False:=j35 g 4 10 9 6 7 8 l4_9 l9_10 l4_6 l6_7 l7_8 l8_10
private lemma o1304 (g:Ctx):T g 4 6 9→T g 6 9 11→F g 4 5 7→F g 5 7 11→False:=j44 g 4 11 6 9 5 7 l4_6 l6_9 l9_11 l4_5 l5_7 l7_11
private lemma o1305 (g:Ctx):T g 4 6 9→T g 6 9 11→F g 4 5 8→F g 5 8 11→False:=j44 g 4 11 6 9 5 8 l4_6 l6_9 l9_11 l4_5 l5_8 l8_11
private lemma o1306 (g:Ctx):T g 4 6 9→T g 6 9 11→F g 4 5 10→F g 5 10 11→False:=j44 g 4 11 6 9 5 10 l4_6 l6_9 l9_11 l4_5 l5_10 l10_11
private lemma o1307 (g:Ctx):T g 4 6 9→T g 6 9 11→F g 4 7 8→F g 7 8 11→False:=j44 g 4 11 6 9 7 8 l4_6 l6_9 l9_11 l4_7 l7_8 l8_11
private lemma o1308 (g:Ctx):T g 4 6 9→T g 6 9 11→F g 4 7 10→F g 7 10 11→False:=j44 g 4 11 6 9 7 10 l4_6 l6_9 l9_11 l4_7 l7_10 l10_11
private lemma o1309 (g:Ctx):T g 4 6 10→T g 6 10 11→F g 4 5 7→F g 5 7 11→False:=j44 g 4 11 6 10 5 7 l4_6 l6_10 l10_11 l4_5 l5_7 l7_11
private lemma o1310 (g:Ctx):T g 4 6 10→T g 6 10 11→F g 4 5 8→F g 5 8 11→False:=j44 g 4 11 6 10 5 8 l4_6 l6_10 l10_11 l4_5 l5_8 l8_11
private lemma o1311 (g:Ctx):T g 4 6 10→T g 6 10 11→F g 4 7 8→F g 7 8 11→False:=j44 g 4 11 6 10 7 8 l4_6 l6_10 l10_11 l4_7 l7_8 l8_11
private lemma o1312 (g:Ctx):T g 4 9 10→T g 9 10 11→F g 4 5 8→F g 5 8 11→False:=j44 g 4 11 9 10 5 8 l4_9 l9_10 l10_11 l4_5 l5_8 l8_11
private lemma o1313 (g:Ctx):T g 4 9 11→F g 4 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 4 11 9 6 7 8 l4_9 l9_11 l4_6 l6_7 l7_8 l8_11
private lemma o1314 (g:Ctx):T g 4 9 11→F g 4 7 8→F g 7 8 10→F g 8 10 11→False:=j35 g 4 11 9 7 8 10 l4_9 l9_11 l4_7 l7_8 l8_10 l10_11
private lemma o1315 (g:Ctx):T g 4 10 11→F g 4 5 7→F g 5 7 8→F g 7 8 11→False:=j35 g 4 11 10 5 7 8 l4_10 l10_11 l4_5 l5_7 l7_8 l8_11
private lemma o1316 (g:Ctx):T g 4 10 11→F g 4 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 4 11 10 6 7 8 l4_10 l10_11 l4_6 l6_7 l7_8 l8_11
private lemma o1317 (g:Ctx):T g 4 6 8→T g 6 8 12→F g 4 5 10→F g 5 10 12→False:=j44 g 4 12 6 8 5 10 l4_6 l6_8 l8_12 l4_5 l5_10 l10_12
private lemma o1318 (g:Ctx):T g 4 6 8→T g 6 8 12→F g 4 7 10→F g 7 10 12→False:=j44 g 4 12 6 8 7 10 l4_6 l6_8 l8_12 l4_7 l7_10 l10_12
private lemma o1319 (g:Ctx):T g 4 6 9→T g 6 9 12→F g 4 5 7→F g 5 7 12→False:=j44 g 4 12 6 9 5 7 l4_6 l6_9 l9_12 l4_5 l5_7 l7_12
private lemma o1320 (g:Ctx):T g 4 6 9→T g 6 9 12→F g 4 7 10→F g 7 10 12→False:=j44 g 4 12 6 9 7 10 l4_6 l6_9 l9_12 l4_7 l7_10 l10_12
private lemma o1321 (g:Ctx):T g 4 6 9→T g 6 9 12→F g 4 7 11→F g 7 11 12→False:=j44 g 4 12 6 9 7 11 l4_6 l6_9 l9_12 l4_7 l7_11 l11_12
private lemma o1322 (g:Ctx):T g 4 6 9→T g 6 9 12→F g 4 9 10→F g 9 10 12→False:=j44 g 4 12 6 9 9 10 l4_6 l6_9 l9_12 l4_9 l9_10 l10_12
private lemma o1323 (g:Ctx):T g 4 6 9→T g 6 9 12→F g 4 9 11→F g 9 11 12→False:=j44 g 4 12 6 9 9 11 l4_6 l6_9 l9_12 l4_9 l9_11 l11_12
private lemma o1324 (g:Ctx):T g 4 6 9→T g 6 9 12→F g 4 10 11→F g 10 11 12→False:=j44 g 4 12 6 9 10 11 l4_6 l6_9 l9_12 l4_10 l10_11 l11_12
private lemma o1325 (g:Ctx):T g 4 6 10→T g 6 10 12→F g 4 5 7→F g 5 7 12→False:=j44 g 4 12 6 10 5 7 l4_6 l6_10 l10_12 l4_5 l5_7 l7_12
private lemma o1326 (g:Ctx):T g 4 6 10→T g 6 10 12→F g 4 7 8→F g 7 8 12→False:=j44 g 4 12 6 10 7 8 l4_6 l6_10 l10_12 l4_7 l7_8 l8_12
private lemma o1327 (g:Ctx):T g 4 6 11→T g 6 11 12→F g 4 5 7→F g 5 7 12→False:=j44 g 4 12 6 11 5 7 l4_6 l6_11 l11_12 l4_5 l5_7 l7_12
private lemma o1328 (g:Ctx):T g 4 6 11→T g 6 11 12→F g 4 5 10→F g 5 10 12→False:=j44 g 4 12 6 11 5 10 l4_6 l6_11 l11_12 l4_5 l5_10 l10_12
private lemma o1329 (g:Ctx):T g 4 6 11→T g 6 11 12→F g 4 7 8→F g 7 8 12→False:=j44 g 4 12 6 11 7 8 l4_6 l6_11 l11_12 l4_7 l7_8 l8_12
private lemma o1330 (g:Ctx):T g 4 6 11→T g 6 11 12→F g 4 7 10→F g 7 10 12→False:=j44 g 4 12 6 11 7 10 l4_6 l6_11 l11_12 l4_7 l7_10 l10_12
private lemma o1331 (g:Ctx):T g 4 6 12→F g 4 7 8→F g 7 8 10→F g 8 10 12→False:=j35 g 4 12 6 7 8 10 l4_6 l6_12 l4_7 l7_8 l8_10 l10_12
private lemma o1332 (g:Ctx):T g 4 9 12→F g 4 5 7→F g 5 7 11→F g 7 11 12→False:=j35 g 4 12 9 5 7 11 l4_9 l9_12 l4_5 l5_7 l7_11 l11_12
private lemma o1333 (g:Ctx):T g 4 9 12→F g 4 6 7→F g 6 7 11→F g 7 11 12→False:=j35 g 4 12 9 6 7 11 l4_9 l9_12 l4_6 l6_7 l7_11 l11_12
private lemma o1334 (g:Ctx):T g 4 9 12→F g 4 6 10→F g 6 10 11→F g 10 11 12→False:=j35 g 4 12 9 6 10 11 l4_9 l9_12 l4_6 l6_10 l10_11 l11_12
private lemma o1335 (g:Ctx):T g 4 11 12→F g 4 6 7→F g 6 7 8→F g 7 8 12→False:=j35 g 4 12 11 6 7 8 l4_11 l11_12 l4_6 l6_7 l7_8 l8_12
private lemma o1336 (g:Ctx):T g 4 6 10→T g 6 10 13→F g 4 5 8→F g 5 8 13→False:=j44 g 4 13 6 10 5 8 l4_6 l6_10 l10_13 l4_5 l5_8 l8_13
private lemma o1337 (g:Ctx):T g 4 6 11→T g 6 11 13→F g 4 5 7→F g 5 7 13→False:=j44 g 4 13 6 11 5 7 l4_6 l6_11 l11_13 l4_5 l5_7 l7_13
private lemma o1338 (g:Ctx):T g 4 6 11→T g 6 11 13→F g 4 5 10→F g 5 10 13→False:=j44 g 4 13 6 11 5 10 l4_6 l6_11 l11_13 l4_5 l5_10 l10_13
private lemma o1339 (g:Ctx):T g 4 6 11→T g 6 11 13→F g 4 7 8→F g 7 8 13→False:=j44 g 4 13 6 11 7 8 l4_6 l6_11 l11_13 l4_7 l7_8 l8_13
private lemma o1340 (g:Ctx):T g 4 6 11→T g 6 11 13→F g 4 7 10→F g 7 10 13→False:=j44 g 4 13 6 11 7 10 l4_6 l6_11 l11_13 l4_7 l7_10 l10_13
private lemma o1341 (g:Ctx):T g 4 10 11→T g 10 11 13→F g 4 5 8→F g 5 8 13→False:=j44 g 4 13 10 11 5 8 l4_10 l10_11 l11_13 l4_5 l5_8 l8_13
private lemma o1342 (g:Ctx):T g 4 10 11→T g 10 11 13→F g 4 7 8→F g 7 8 13→False:=j44 g 4 13 10 11 7 8 l4_10 l10_11 l11_13 l4_7 l7_8 l8_13
private lemma o1343 (g:Ctx):T g 4 11 12→T g 11 12 13→F g 4 7 10→F g 7 10 13→False:=j44 g 4 13 11 12 7 10 l4_11 l11_12 l12_13 l4_7 l7_10 l10_13
private lemma o1344 (g:Ctx):T g 4 10 12→T g 10 12 14→F g 4 7 13→F g 7 13 14→False:=j44 g 4 14 10 12 7 13 l4_10 l10_12 l12_14 l4_7 l7_13 l13_14
private lemma o1345 (g:Ctx):T g 4 6 14→F g 4 5 7→F g 5 7 10→F g 7 10 14→False:=j35 g 4 14 6 5 7 10 l4_6 l6_14 l4_5 l5_7 l7_10 l10_14
private lemma o1346 (g:Ctx):T g 4 6 14→F g 4 7 9→F g 7 9 10→F g 9 10 14→False:=j35 g 4 14 6 7 9 10 l4_6 l6_14 l4_7 l7_9 l9_10 l10_14
private lemma o1347 (g:Ctx):T g 4 9 14→F g 4 5 9→F g 5 9 10→F g 9 10 14→False:=j35 g 4 14 9 5 9 10 l4_9 l9_14 l4_5 l5_9 l9_10 l10_14
private lemma o1348 (g:Ctx):T g 4 9 14→F g 4 6 8→F g 6 8 13→F g 8 13 14→False:=j35 g 4 14 9 6 8 13 l4_9 l9_14 l4_6 l6_8 l8_13 l13_14
private lemma o1349 (g:Ctx):T g 4 9 14→F g 4 6 9→F g 6 9 10→F g 9 10 14→False:=j35 g 4 14 9 6 9 10 l4_9 l9_14 l4_6 l6_9 l9_10 l10_14
private lemma o1350 (g:Ctx):T g 4 9 14→F g 4 6 10→F g 6 10 11→F g 10 11 14→False:=j35 g 4 14 9 6 10 11 l4_9 l9_14 l4_6 l6_10 l10_11 l11_14
private lemma o1351 (g:Ctx):T g 4 9 14→F g 4 6 10→F g 6 10 13→F g 10 13 14→False:=j35 g 4 14 9 6 10 13 l4_9 l9_14 l4_6 l6_10 l10_13 l13_14
private lemma o1352 (g:Ctx):T g 4 9 14→F g 4 6 11→F g 6 11 12→F g 11 12 14→False:=j35 g 4 14 9 6 11 12 l4_9 l9_14 l4_6 l6_11 l11_12 l12_14
private lemma o1353 (g:Ctx):T g 4 9 14→F g 4 6 11→F g 6 11 13→F g 11 13 14→False:=j35 g 4 14 9 6 11 13 l4_9 l9_14 l4_6 l6_11 l11_13 l13_14
private lemma o1354 (g:Ctx):T g 4 9 14→F g 4 7 8→F g 7 8 12→F g 8 12 14→False:=j35 g 4 14 9 7 8 12 l4_9 l9_14 l4_7 l7_8 l8_12 l12_14
private lemma o1355 (g:Ctx):T g 4 9 14→F g 4 7 8→F g 7 8 13→F g 8 13 14→False:=j35 g 4 14 9 7 8 13 l4_9 l9_14 l4_7 l7_8 l8_13 l13_14
private lemma o1356 (g:Ctx):T g 4 9 14→F g 4 8 12→F g 8 12 13→F g 12 13 14→False:=j35 g 4 14 9 8 12 13 l4_9 l9_14 l4_8 l8_12 l12_13 l13_14
private lemma o1357 (g:Ctx):T g 4 9 14→F g 4 10 11→F g 10 11 13→F g 11 13 14→False:=j35 g 4 14 9 10 11 13 l4_9 l9_14 l4_10 l10_11 l11_13 l13_14
private lemma o1358 (g:Ctx):T g 4 9 14→F g 4 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 4 14 9 11 12 13 l4_9 l9_14 l4_11 l11_12 l12_13 l13_14
private lemma o1359 (g:Ctx):T g 4 10 14→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=j35 g 4 14 10 9 11 13 l4_10 l10_14 l4_9 l9_11 l11_13 l13_14
private lemma o1360 (g:Ctx):T g 4 12 14→F g 4 9 12→F g 9 12 13→F g 12 13 14→False:=j35 g 4 14 12 9 12 13 l4_12 l12_14 l4_9 l9_12 l12_13 l13_14
private lemma o1361 (g:Ctx):T g 4 6 15→F g 4 7 9→F g 7 9 14→F g 9 14 15→False:=j35 g 4 15 6 7 9 14 l4_6 l6_15 l4_7 l7_9 l9_14 l14_15
private lemma o1362 (g:Ctx):T g 4 6 15→F g 4 7 10→F g 7 10 14→F g 10 14 15→False:=j35 g 4 15 6 7 10 14 l4_6 l6_15 l4_7 l7_10 l10_14 l14_15
private lemma o1363 (g:Ctx):T g 4 6 15→F g 4 9 10→F g 9 10 14→F g 10 14 15→False:=j35 g 4 15 6 9 10 14 l4_6 l6_15 l4_9 l9_10 l10_14 l14_15
private lemma o1364 (g:Ctx):T g 4 9 15→F g 4 6 9→F g 6 9 10→F g 9 10 15→False:=j35 g 4 15 9 6 9 10 l4_9 l9_15 l4_6 l6_9 l9_10 l10_15
private lemma o1365 (g:Ctx):T g 4 9 15→F g 4 6 11→F g 6 11 12→F g 11 12 15→False:=j35 g 4 15 9 6 11 12 l4_9 l9_15 l4_6 l6_11 l11_12 l12_15
private lemma o1366 (g:Ctx):T g 4 9 15→F g 4 7 11→F g 7 11 12→F g 11 12 15→False:=j35 g 4 15 9 7 11 12 l4_9 l9_15 l4_7 l7_11 l11_12 l12_15
private lemma o1367 (g:Ctx):T g 4 9 15→F g 4 11 13→F g 11 13 14→F g 13 14 15→False:=j35 g 4 15 9 11 13 14 l4_9 l9_15 l4_11 l11_13 l13_14 l14_15
private lemma o1368 (g:Ctx):T g 4 14 15→F g 4 6 9→F g 6 9 10→F g 9 10 15→False:=j35 g 4 15 14 6 9 10 l4_14 l14_15 l4_6 l6_9 l9_10 l10_15
private lemma o1369 (g:Ctx):T g 4 14 15→F g 4 9 12→F g 9 12 13→F g 12 13 15→False:=j35 g 4 15 14 9 12 13 l4_14 l14_15 l4_9 l9_12 l12_13 l13_15
private lemma o1370 (g:Ctx):T g 5 6 9→T g 6 9 11→F g 5 7 8→F g 7 8 11→False:=j44 g 5 11 6 9 7 8 l5_6 l6_9 l9_11 l5_7 l7_8 l8_11
private lemma o1371 (g:Ctx):T g 5 6 9→T g 6 9 11→F g 5 7 10→F g 7 10 11→False:=j44 g 5 11 6 9 7 10 l5_6 l6_9 l9_11 l5_7 l7_10 l10_11
private lemma o1372 (g:Ctx):T g 5 6 9→T g 6 9 11→F g 5 8 10→F g 8 10 11→False:=j44 g 5 11 6 9 8 10 l5_6 l6_9 l9_11 l5_8 l8_10 l10_11
private lemma o1373 (g:Ctx):T g 5 6 9→T g 6 9 11→F g 5 9 10→F g 9 10 11→False:=j44 g 5 11 6 9 9 10 l5_6 l6_9 l9_11 l5_9 l9_10 l10_11
private lemma o1374 (g:Ctx):T g 5 6 9→T g 6 9 12→F g 5 6 10→F g 6 10 12→False:=j44 g 5 12 6 9 6 10 l5_6 l6_9 l9_12 l5_6 l6_10 l10_12
private lemma o1375 (g:Ctx):T g 5 6 9→T g 6 9 12→F g 5 7 10→F g 7 10 12→False:=j44 g 5 12 6 9 7 10 l5_6 l6_9 l9_12 l5_7 l7_10 l10_12
private lemma o1376 (g:Ctx):T g 5 6 9→T g 6 9 12→F g 5 7 11→F g 7 11 12→False:=j44 g 5 12 6 9 7 11 l5_6 l6_9 l9_12 l5_7 l7_11 l11_12
private lemma o1377 (g:Ctx):T g 5 6 9→T g 6 9 12→F g 5 8 10→F g 8 10 12→False:=j44 g 5 12 6 9 8 10 l5_6 l6_9 l9_12 l5_8 l8_10 l10_12
private lemma o1378 (g:Ctx):T g 5 6 9→T g 6 9 12→F g 5 8 11→F g 8 11 12→False:=j44 g 5 12 6 9 8 11 l5_6 l6_9 l9_12 l5_8 l8_11 l11_12
private lemma o1379 (g:Ctx):T g 5 6 9→T g 6 9 12→F g 5 9 11→F g 9 11 12→False:=j44 g 5 12 6 9 9 11 l5_6 l6_9 l9_12 l5_9 l9_11 l11_12
private lemma o1380 (g:Ctx):T g 5 6 9→T g 6 9 12→F g 5 10 11→F g 10 11 12→False:=j44 g 5 12 6 9 10 11 l5_6 l6_9 l9_12 l5_10 l10_11 l11_12
private lemma o1381 (g:Ctx):T g 5 6 9→T g 6 9 14→F g 5 11 13→F g 11 13 14→False:=j44 g 5 14 6 9 11 13 l5_6 l6_9 l9_14 l5_11 l11_13 l13_14
private lemma o1382 (g:Ctx):T g 5 6 9→T g 6 9 14→F g 5 12 13→F g 12 13 14→False:=j44 g 5 14 6 9 12 13 l5_6 l6_9 l9_14 l5_12 l12_13 l13_14
private lemma o1383 (g:Ctx):T g 5 7 9→T g 7 9 14→F g 5 10 13→F g 10 13 14→False:=j44 g 5 14 7 9 10 13 l5_7 l7_9 l9_14 l5_10 l10_13 l13_14
private lemma o1384 (g:Ctx):T g 5 7 9→T g 7 9 14→F g 5 11 13→F g 11 13 14→False:=j44 g 5 14 7 9 11 13 l5_7 l7_9 l9_14 l5_11 l11_13 l13_14
private lemma o1385 (g:Ctx):T g 5 7 10→T g 7 10 14→F g 5 11 13→F g 11 13 14→False:=j44 g 5 14 7 10 11 13 l5_7 l7_10 l10_14 l5_11 l11_13 l13_14
private lemma o1386 (g:Ctx):T g 5 6 14→F g 5 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 5 14 6 11 12 13 l5_6 l6_14 l5_11 l11_12 l12_13 l13_14
private lemma o1387 (g:Ctx):T g 5 6 15→F g 5 9 10→F g 9 10 14→F g 10 14 15→False:=j35 g 5 15 6 9 10 14 l5_6 l6_15 l5_9 l9_10 l10_14 l14_15
private lemma o1388 (g:Ctx):T g 6 9 10→T g 9 10 11→F g 6 7 8→F g 7 8 11→False:=j44 g 6 11 9 10 7 8 l6_9 l9_10 l10_11 l6_7 l7_8 l8_11
private lemma o1389 (g:Ctx):T g 6 9 11→F g 6 7 8→F g 7 8 9→F g 8 9 11→False:=j35 g 6 11 9 7 8 9 l6_9 l9_11 l6_7 l7_8 l8_9 l9_11
private lemma o1390 (g:Ctx):T g 6 9 11→F g 6 7 8→F g 7 8 10→F g 8 10 11→False:=j35 g 6 11 9 7 8 10 l6_9 l9_11 l6_7 l7_8 l8_10 l10_11
private lemma o1391 (g:Ctx):T g 6 9 11→T g 9 11 12→F g 6 7 8→F g 7 8 12→False:=j44 g 6 12 9 11 7 8 l6_9 l9_11 l11_12 l6_7 l7_8 l8_12
private lemma o1392 (g:Ctx):T g 6 10 11→T g 10 11 12→F g 6 7 8→F g 7 8 12→False:=j44 g 6 12 10 11 7 8 l6_10 l10_11 l11_12 l6_7 l7_8 l8_12
private lemma o1393 (g:Ctx):T g 6 9 12→F g 6 7 8→F g 7 8 10→F g 8 10 12→False:=j35 g 6 12 9 7 8 10 l6_9 l9_12 l6_7 l7_8 l8_10 l10_12
private lemma o1394 (g:Ctx):T g 6 9 12→F g 6 7 8→F g 7 8 11→F g 8 11 12→False:=j35 g 6 12 9 7 8 11 l6_9 l9_12 l6_7 l7_8 l8_11 l11_12
private lemma o1395 (g:Ctx):T g 6 9 12→F g 6 7 9→F g 7 9 11→F g 9 11 12→False:=j35 g 6 12 9 7 9 11 l6_9 l9_12 l6_7 l7_9 l9_11 l11_12
private lemma o1396 (g:Ctx):T g 6 9 12→F g 6 7 10→F g 7 10 11→F g 10 11 12→False:=j35 g 6 12 9 7 10 11 l6_9 l9_12 l6_7 l7_10 l10_11 l11_12
private lemma o1397 (g:Ctx):T g 6 10 11→T g 10 11 13→F g 6 7 8→F g 7 8 13→False:=j44 g 6 13 10 11 7 8 l6_10 l10_11 l11_13 l6_7 l7_8 l8_13
private lemma o1398 (g:Ctx):T g 6 9 13→F g 6 7 8→F g 7 8 10→F g 8 10 13→False:=j35 g 6 13 9 7 8 10 l6_9 l9_13 l6_7 l7_8 l8_10 l10_13
private lemma o1399 (g:Ctx):T g 6 9 14→F g 6 7 8→F g 7 8 9→F g 8 9 14→False:=j35 g 6 14 9 7 8 9 l6_9 l9_14 l6_7 l7_8 l8_9 l9_14
private lemma o1400 (g:Ctx):T g 6 9 14→F g 6 7 8→F g 7 8 11→F g 8 11 14→False:=j35 g 6 14 9 7 8 11 l6_9 l9_14 l6_7 l7_8 l8_11 l11_14
private lemma o1401 (g:Ctx):T g 6 9 14→F g 6 7 8→F g 7 8 13→F g 8 13 14→False:=j35 g 6 14 9 7 8 13 l6_9 l9_14 l6_7 l7_8 l8_13 l13_14
private lemma o1402 (g:Ctx):T g 6 9 14→F g 6 7 10→F g 7 10 11→F g 10 11 14→False:=j35 g 6 14 9 7 10 11 l6_9 l9_14 l6_7 l7_10 l10_11 l11_14
private lemma o1403 (g:Ctx):T g 6 9 14→F g 6 7 10→F g 7 10 13→F g 10 13 14→False:=j35 g 6 14 9 7 10 13 l6_9 l9_14 l6_7 l7_10 l10_13 l13_14
private lemma o1404 (g:Ctx):T g 6 9 14→F g 6 7 11→F g 7 11 12→F g 11 12 14→False:=j35 g 6 14 9 7 11 12 l6_9 l9_14 l6_7 l7_11 l11_12 l12_14
private lemma o1405 (g:Ctx):T g 6 9 14→F g 6 7 11→F g 7 11 13→F g 11 13 14→False:=j35 g 6 14 9 7 11 13 l6_9 l9_14 l6_7 l7_11 l11_13 l13_14
private lemma o1406 (g:Ctx):T g 6 9 14→F g 6 7 12→F g 7 12 13→F g 12 13 14→False:=j35 g 6 14 9 7 12 13 l6_9 l9_14 l6_7 l7_12 l12_13 l13_14
private lemma o1407 (g:Ctx):T g 6 9 14→F g 6 8 10→F g 8 10 13→F g 10 13 14→False:=j35 g 6 14 9 8 10 13 l6_9 l9_14 l6_8 l8_10 l10_13 l13_14
private lemma o1408 (g:Ctx):T g 6 9 14→F g 6 8 12→F g 8 12 13→F g 12 13 14→False:=j35 g 6 14 9 8 12 13 l6_9 l9_14 l6_8 l8_12 l12_13 l13_14
private lemma o1409 (g:Ctx):T g 6 9 14→F g 6 10 11→F g 10 11 12→F g 11 12 14→False:=j35 g 6 14 9 10 11 12 l6_9 l9_14 l6_10 l10_11 l11_12 l12_14
private lemma o1410 (g:Ctx):T g 6 9 14→F g 6 10 11→F g 10 11 13→F g 11 13 14→False:=j35 g 6 14 9 10 11 13 l6_9 l9_14 l6_10 l10_11 l11_13 l13_14
private lemma o1411 (g:Ctx):T g 6 9 14→F g 6 10 12→F g 10 12 13→F g 12 13 14→False:=j35 g 6 14 9 10 12 13 l6_9 l9_14 l6_10 l10_12 l12_13 l13_14
private lemma o1412 (g:Ctx):T g 6 9 14→F g 6 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 6 14 9 11 12 13 l6_9 l9_14 l6_11 l11_12 l12_13 l13_14
private lemma o1413 (g:Ctx):T g 6 10 14→F g 6 7 11→F g 7 11 13→F g 11 13 14→False:=j35 g 6 14 10 7 11 13 l6_10 l10_14 l6_7 l7_11 l11_13 l13_14
private lemma o1414 (g:Ctx):T g 6 9 15→F g 6 7 13→F g 7 13 14→F g 13 14 15→False:=j35 g 6 15 9 7 13 14 l6_9 l9_15 l6_7 l7_13 l13_14 l14_15
private lemma o1415 (g:Ctx):T g 6 9 15→F g 6 10 11→F g 10 11 12→F g 11 12 15→False:=j35 g 6 15 9 10 11 12 l6_9 l9_15 l6_10 l10_11 l11_12 l12_15
private lemma o1416 (g:Ctx):T g 6 9 15→F g 6 10 11→F g 10 11 14→F g 11 14 15→False:=j35 g 6 15 9 10 11 14 l6_9 l9_15 l6_10 l10_11 l11_14 l14_15
private lemma o1417 (g:Ctx):T g 6 9 15→F g 6 10 12→F g 10 12 14→F g 12 14 15→False:=j35 g 6 15 9 10 12 14 l6_9 l9_15 l6_10 l10_12 l12_14 l14_15
private lemma o1418 (g:Ctx):T g 6 9 15→F g 6 11 12→F g 11 12 14→F g 12 14 15→False:=j35 g 6 15 9 11 12 14 l6_9 l9_15 l6_11 l11_12 l12_14 l14_15
private lemma o1419 (g:Ctx):T g 6 9 15→F g 6 11 13→F g 11 13 14→F g 13 14 15→False:=j35 g 6 15 9 11 13 14 l6_9 l9_15 l6_11 l11_13 l13_14 l14_15
private lemma o1420 (g:Ctx):T g 6 14 15→F g 6 7 12→F g 7 12 13→F g 12 13 15→False:=j35 g 6 15 14 7 12 13 l6_14 l14_15 l6_7 l7_12 l12_13 l13_15
private lemma o1421 (g:Ctx):T g 7 9 10→T g 9 10 14→F g 7 11 13→F g 11 13 14→False:=j44 g 7 14 9 10 11 13 l7_9 l9_10 l10_14 l7_11 l11_13 l13_14
private lemma o1422 (g:Ctx):T g 7 10 11→T g 10 11 14→F g 7 12 13→F g 12 13 14→False:=j44 g 7 14 10 11 12 13 l7_10 l10_11 l11_14 l7_12 l12_13 l13_14
private lemma o1423 (g:Ctx):T g 7 10 12→T g 10 12 14→F g 7 11 13→F g 11 13 14→False:=j44 g 7 14 10 12 11 13 l7_10 l10_12 l12_14 l7_11 l11_13 l13_14
private lemma o1424 (g:Ctx):T g 7 9 10→T g 9 10 15→F g 7 12 13→F g 12 13 15→False:=j44 g 7 15 9 10 12 13 l7_9 l9_10 l10_15 l7_12 l12_13 l13_15
private lemma o1425 (g:Ctx):T g 7 10 14→T g 10 14 15→F g 7 12 13→F g 12 13 15→False:=j44 g 7 15 10 14 12 13 l7_10 l10_14 l14_15 l7_12 l12_13 l13_15
private lemma o1426 (g:Ctx):T g 8 11 12→T g 11 12 13→F g 8 10 11→F g 10 11 13→False:=j44 g 8 13 11 12 10 11 l8_11 l11_12 l12_13 l8_10 l10_11 l11_13
private lemma o1427 (g:Ctx):T g 8 10 11→T g 10 11 14→F g 8 12 13→F g 12 13 14→False:=j44 g 8 14 10 11 12 13 l8_10 l10_11 l11_14 l8_12 l12_13 l13_14
private lemma o1428 (g:Ctx):T g 8 11 12→T g 11 12 14→F g 8 10 13→F g 10 13 14→False:=j44 g 8 14 11 12 10 13 l8_11 l11_12 l12_14 l8_10 l10_13 l13_14
private lemma o1429 (g:Ctx):T g 8 9 14→F g 8 10 12→F g 10 12 13→F g 12 13 14→False:=j35 g 8 14 9 10 12 13 l8_9 l9_14 l8_10 l10_12 l12_13 l13_14
private lemma o1430 (g:Ctx):T g 8 11 12→T g 11 12 15→F g 8 13 14→F g 13 14 15→False:=j44 g 8 15 11 12 13 14 l8_11 l11_12 l12_15 l8_13 l13_14 l14_15
private lemma o1431 (g:Ctx):T g 8 11 14→T g 11 14 15→F g 8 12 13→F g 12 13 15→False:=j44 g 8 15 11 14 12 13 l8_11 l11_14 l14_15 l8_12 l12_13 l13_15
private lemma o1432 (g:Ctx):T g 8 12 14→T g 12 14 15→F g 8 10 13→F g 10 13 15→False:=j44 g 8 15 12 14 10 13 l8_12 l12_14 l14_15 l8_10 l10_13 l13_15
private lemma o1433 (g:Ctx):T g 9 10 14→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 9 14 10 11 12 13 l9_10 l10_14 l9_11 l11_12 l12_13 l13_14
private lemma o1434 (g:Ctx):T g 9 13 14→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 9 14 13 11 12 13 l9_13 l13_14 l9_11 l11_12 l12_13 l13_14
private lemma o1435 (g:Ctx):T g 9 10 15→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=j35 g 9 15 10 11 13 14 l9_10 l10_15 l9_11 l11_13 l13_14 l14_15
private lemma o1436 (g:Ctx):T g 9 14 15→F g 9 10 11→F g 10 11 13→F g 11 13 15→False:=j35 g 9 15 14 10 11 13 l9_14 l14_15 l9_10 l10_11 l11_13 l13_15
private lemma o1437 (g:Ctx):T g 9 14 15→F g 9 10 12→F g 10 12 13→F g 12 13 15→False:=j35 g 9 15 14 10 12 13 l9_14 l14_15 l9_10 l10_12 l12_13 l13_15
private lemma o1438 (g:Ctx):T g 9 14 15→F g 9 11 12→F g 11 12 13→F g 12 13 15→False:=j35 g 9 15 14 11 12 13 l9_14 l14_15 l9_11 l11_12 l12_13 l13_15
private lemma o1439 (g:Ctx):T g 10 14 15→F g 10 11 12→F g 11 12 13→F g 12 13 15→False:=j35 g 10 15 14 11 12 13 l10_14 l14_15 l10_11 l11_12 l12_13 l13_15
private lemma o1440 (g:Ctx):T g 6 7 8→False:=hu0_0 g
private lemma o1441 (g:Ctx):T g 7 8 9→False:=hu1_0 g
private lemma o1442 (g:Ctx):F g 5 6 7→False:=hu2_0 g
private lemma o1443 (g:Ctx):F g 8 9 10→False:=hu3_0 g
private lemma o1444 (g:Ctx):T g 12 13 14→False:=hn5 g
private lemma o1445 (g:Ctx):F g 6 9 11→False:=hu6_0 g
private lemma o1446 (g:Ctx):T g 1 2 3→False:=hn8 g
private lemma o1447 (g:Ctx):T g 7 8 11→False:=hn9 g
private lemma o1448 (g:Ctx):T g 5 6 9→T g 11 13 14→False:=hn10 g
private lemma o1449 (g:Ctx):F g 5 6 9→False:=hu11_0 g
private lemma o1450 (g:Ctx):F g 6 9 12→False:=hu12_0 g
private lemma o1451 (g:Ctx):F g 2 4 7→False:=hu12_1 g

private lemma r0 (g:Ctx):F g 2 3 4→T g 9 10 11→T g 4 9 11→F g 9 10 15→F g 11 12 14→F g 12 14 15→T g 11 12 13→F g 4 7 11→False:=
 fun a0 a1 _a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o836 g a7 p a4 a5
 have u6:=f fun p=>o1388 g p a1 u0 u3
 have u7:=t fun p=>o208 g u4 u1 p
 have u8:=f fun p=>o521 g p u4 u1
 have u9:=t fun p=>o1370 g u4 u1 p u3
 have u10:=f fun p=>o566 g p u5 a6
 have u11:=f fun p=>o552 g u7 p a6
 have u12:=t fun p=>o697 g u2 a0 p u8
 have u13:=t fun p=>o832 g p u11 a4 a5
 have u14:=f fun p=>o478 g u12 p u9
 have u15:=f fun p=>o164 g u14 a7 p
 have u16:=f fun p=>o1304 g p u1 u14 u10
 have u17:=t fun p=>o827 g u15 p a4 a5
 have u18:=t fun p=>o687 g p u16 u6 a3
 have u19:=t fun p=>o698 g u2 a0 p u16
 have u20:=f fun p=>o506 g p u17 a6
 have u21:=t fun p=>o1187 g u19 u13 p u10
 have u22:=t fun p=>o931 g u18 u13 p u20
 o336 g u22 u21 u9
private lemma r1 (g:Ctx):T g 9 10 11→F g 11 12 14→F g 4 7 11→T g 4 9 11→F g 9 10 15→F g 12 14 15→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1451 g p
 have u5:=t fun p=>o836 g a2 p a1 a5
 have u6:=t fun p=>r0 g p a0 a3 a4 a1 a5 a6 a2
 have u7:=t fun p=>o1313 g a3 p u0 u2
 have u8:=f fun p=>o1388 g p a0 u0 u2
 have u9:=f fun p=>o521 g p u3 u1
 have u10:=t fun p=>o1370 g u3 u1 p u2
 have u11:=f fun p=>o566 g p u5 a6
 have u12:=f fun p=>o390 g u6 p u7
 have u13:=t fun p=>o796 g u12 p u8 a4
 have u14:=t fun p=>o1304 g u13 u1 p u11
 have u15:=t fun p=>o1307 g u13 u1 p u2
 have u16:=f fun p=>o424 g p u14 u10
 have u17:=f fun p=>o322 g p u4 u15
 have u18:=f fun p=>o393 g u6 p u15
 have u19:=f fun p=>o865 g p u17 u16 u9
 have u20:=f fun p=>o1200 g p u1 u18 a2
 o678 g u19 u20 u8 a4
private lemma r2 (g:Ctx):F g 11 12 14→T g 11 12 13→F g 12 14 15→F g 4 7 11→T g 4 9 11→F g 9 10 15→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o836 g a3 p a0 a2
 have u6:=f fun p=>o535 g a4 p a1
 have u7:=f fun p=>r1 g p a0 a3 a4 a5 a2 a1
 have u8:=t fun p=>o208 g u4 u1 p
 have u9:=t fun p=>o1370 g u4 u1 p u3
 have u10:=f fun p=>o517 g p u5 a1
 have u11:=f fun p=>o566 g p u5 a1
 have u12:=t fun p=>o782 g p u6 a0 a2
 have u13:=t fun p=>o852 g u7 p a0 a2
 have u14:=f fun p=>o552 g u8 p a1
 have u15:=t fun p=>o1039 g u12 u2 p u10
 have u16:=f fun p=>o590 g p u13 a1
 have u17:=t fun p=>o819 g p u14 a0 a2
 have u18:=f fun p=>o1418 g p u14 a0 a2
 have u19:=t fun p=>o1390 g u1 u0 p u16
 have u20:=f fun p=>o413 g u15 p u19
 have u21:=f fun p=>o454 g p u9 u19
 have u22:=f fun p=>o1204 g p u1 u20 u3
 have u23:=f fun p=>o1114 g p u17 u21 u11
 o722 g u2 u23 u22 u18
private lemma r3 (g:Ctx):T g 6 9 15→F g 4 7 10→F g 6 10 11→T g 4 6 11→F g 13 14 15→F g 4 7 8→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>o290 g u1 a4 p
 have u9:=t fun p=>o174 g a3 u2 p
 have u10:=t fun p=>o255 g p a2 u2
 have u11:=f fun p=>o187 g a5 u4 p
 have u12:=f fun p=>o1307 g p u2 a5 u4
 have u13:=f fun p=>o543 g u5 u2 p
 have u14:=f fun p=>o544 g u5 u2 p
 have u15:=t fun p=>o1370 g u5 u2 p u4
 have u16:=f fun p=>o1448 g u5 p
 have u17:=t fun p=>o1394 g u6 u0 u4 p
 have u18:=f fun p=>o289 g u8 a4 p
 have u19:=f fun p=>o542 g u5 u10 p
 have u20:=t fun p=>o854 g u13 p u1 a4
 have u21:=t fun p=>o695 g p u14 u16 a4
 have u22:=t fun p=>o823 g p u14 u16 a4
 have u23:=t fun p=>o1419 g a0 p u16 a4
 have u24:=t fun p=>r2 g p u20 u18 u11 u9 u19
 have u25:=f fun p=>o489 g p a3 u23
 have u26:=t fun p=>o1339 g a3 u23 a5 p
 have u27:=t fun p=>o1340 g a3 u23 a1 p
 have u28:=t fun p=>o698 g u3 p u25 u12
 have u29:=f fun p=>o348 g p u15 u26
 have u30:=f fun p=>o559 g u15 u26 p
 have u31:=t fun p=>o72 g u28 u7 p
 have u32:=f fun p=>o1430 g u17 p u30 a4
 have u33:=f fun p=>o415 g u31 p u26
 have u34:=t fun p=>o1415 g a0 a2 p u32
 have u35:=f fun p=>o581 g p u34 u20
 have u36:=f fun p=>o590 g p u34 u20
 have u37:=t fun p=>o946 g u21 u29 p u35
 have u38:=t fun p=>o1222 g u22 u33 p u36
 have u39:=f fun p=>o564 g u37 u27 p
 have u40:=f fun p=>o557 g u15 u38 p
 o1428 g u17 u24 u40 u39
private lemma r4 (g:Ctx):F g 6 9 15→F g 1 2 4→F g 13 14 15→F g 3 6 9→F g 5 7 11→F g 4 6 9→T g 3 4 5→F g 3 4 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o730 g a1 p a5 a0
 have u6:=t fun p=>o670 g p a7 a5 a0
 have u7:=t fun p=>o746 g p a7 a5 a0
 have u8:=t fun p=>o208 g u3 u1 p
 have u9:=f fun p=>o543 g u3 u1 p
 have u10:=t fun p=>o1370 g u3 u1 p u2
 have u11:=f fun p=>o1448 g u3 p
 have u12:=f fun p=>o546 g u3 u4 p
 have u13:=t fun p=>o1376 g u3 u4 a4 p
 have u14:=f fun p=>o300 g p u7 a6
 have u15:=t fun p=>o854 g u9 p u0 a2
 have u16:=t fun p=>o824 g p u12 u0 a2
 have u17:=t fun p=>o623 g u14 p a3 a0
 have u18:=f fun p=>o476 g p u13 u15
 have u19:=f fun p=>o552 g u8 p u15
 have u20:=t fun p=>o1253 g u16 a7 p u19
 have u21:=f fun p=>o438 g u5 u20 p
 have u22:=t fun p=>o1124 g u5 u20 p a4
 have u23:=t fun p=>o1126 g u5 u20 p u2
 have u24:=t fun p=>o820 g p u21 u11 a2
 have u25:=f fun p=>o353 g p u22 u10
 have u26:=t fun p=>o1021 g u17 u24 p u18
 have u27:=t fun p=>o857 g u6 a6 p u25
 o298 g u27 u26 u23
private lemma r5 (g:Ctx):F g 4 7 8→T g 6 9 15→F g 6 10 11→F g 13 14 15→T g 2 3 4→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o208 g u4 u2 p
 have u7:=f fun p=>o543 g u4 u2 p
 have u8:=f fun p=>o544 g u4 u2 p
 have u9:=f fun p=>o1448 g u4 p
 have u10:=f fun p=>o546 g u4 u5 p
 have u11:=t fun p=>o854 g u7 p u1 a3
 have u12:=t fun p=>o823 g p u8 u9 a3
 have u13:=t fun p=>o839 g p u8 u9 a3
 have u14:=t fun p=>o824 g p u10 u1 a3
 have u15:=f fun p=>o552 g u6 p u11
 have u16:=t fun p=>o1219 g u12 p a0 u3
 have u17:=t fun p=>o1313 g u13 p u0 u3
 have u18:=f fun p=>o394 g a4 u16 p
 have u19:=f fun p=>o390 g a4 p u17
 have u20:=f fun p=>r3 g a1 u18 a2 p a3 a0
 o1253 g u14 u19 u20 u15
private lemma r6 (g:Ctx):T g 6 9 15→T g 2 3 4→F g 13 14 15→F g 6 10 11→F g 4 5 8→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=t fun p=>r5 g p a0 a3 a2 a1
 have u7:=t fun p=>o208 g u3 u2 p
 have u8:=f fun p=>o543 g u3 u2 p
 have u9:=f fun p=>o1448 g u3 p
 have u10:=f fun p=>o546 g u3 u4 p
 have u11:=f fun p=>o160 g p u6 a4
 have u12:=t fun p=>o166 g p u0 u6
 have u13:=f fun p=>o393 g a1 p u6
 have u14:=f fun p=>o439 g u5 u6 p
 have u15:=f fun p=>o441 g u5 u6 p
 have u16:=t fun p=>o854 g u8 p u1 a2
 have u17:=t fun p=>o849 g a3 p u9 a2
 have u18:=t fun p=>o1419 g a0 p u9 a2
 have u19:=t fun p=>o696 g p u10 u1 a2
 have u20:=t fun p=>o824 g p u10 u1 a2
 have u21:=f fun p=>o391 g a1 p u12
 have u22:=f fun p=>o245 g u0 u14 p
 have u23:=t fun p=>o1390 g u2 u0 u14 p
 have u24:=f fun p=>o249 g u0 u15 p
 have u25:=f fun p=>o552 g u7 p u16
 have u26:=f fun p=>o590 g u23 p u16
 have u27:=t fun p=>o1414 g a0 u24 p a2
 have u28:=t fun p=>o1253 g u20 u21 p u25
 have u29:=t fun p=>o1258 g u20 p a3 u26
 have u30:=t fun p=>o1396 g u4 u22 p u26
 have u31:=f fun p=>o450 g u5 p u27
 have u32:=t fun p=>o1337 g u28 u18 u11 p
 have u33:=f fun p=>o562 g p u30 u17
 have u34:=f fun p=>o1264 g p u18 u13 u31
 have u35:=f fun p=>o349 g p u32 u27
 have u36:=t fun p=>o949 g u19 p u34 u25
 o908 g u36 u29 u35 u33
private lemma r7 (g:Ctx):T g 2 3 4→T g 2 4 5→F g 5 7 11→T g 1 4 5→F g 13 14 15→F g 3 6 9→F g 4 6 9→T g 3 4 5→F g 6 10 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=f fun p=>o388 g a0 a7 p
 have u6:=f fun p=>o544 g u4 u1 p
 have u7:=t fun p=>o1370 g u4 u1 p u3
 have u8:=f fun p=>o1448 g u4 p
 have u9:=f fun p=>r6 g p a0 a4 a8 u5
 have u10:=t fun p=>o823 g p u6 u8 a4
 have u11:=t fun p=>o839 g p u6 u8 a4
 have u12:=f fun p=>o146 g a5 u9 p
 have u13:=t fun p=>o1313 g u11 p u0 u3
 have u14:=f fun p=>o145 g u12 u9 p
 have u15:=f fun p=>o390 g a0 p u13
 have u16:=t fun p=>r4 g u9 p a4 a5 a2 a6 a7 u15
 have u17:=t fun p=>o45 g u16 a3 p
 have u18:=f fun p=>o291 g p u16 a1
 have u19:=f fun p=>o353 g u17 p u7
 have u20:=t fun p=>o608 g u18 u2 p u14
 o1118 g u20 u10 u19 a2
private lemma r8 (g:Ctx):F g 6 9 15→F g 2 3 4→F g 5 7 11→T g 4 9 11→T g 3 6 7→F g 4 6 9→F g 3 6 9→False:=
 fun a0 a1 a2 a3 _a4 a5 a6=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1446 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=f fun p=>o181 g a5 a0 p
 have u5:=t fun p=>o722 g u1 p a6 a0
 have u6:=f fun p=>o453 g p u3 u0
 have u7:=t fun p=>o1370 g u3 u0 p u2
 have u8:=f fun p=>o180 g u4 a0 p
 have u9:=t fun p=>o76 g p u6 u5
 have u10:=t fun p=>o710 g u1 a1 p u8
 have u11:=f fun p=>o400 g u9 p u7
 o1190 g u10 a3 u11 a2
private lemma r9 (g:Ctx):F g 2 3 4→F g 4 6 9→F g 5 7 11→F g 13 14 15→F g 6 10 11→F g 3 6 9→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=f fun p=>o37 g u3 a0 p
 have u8:=t fun p=>o698 g u3 a0 p a1
 have u9:=f fun p=>o217 g a2 u4 p
 have u10:=t fun p=>o208 g u5 u2 p
 have u11:=f fun p=>o496 g p u5 u2
 have u12:=f fun p=>o543 g u5 u2 p
 have u13:=f fun p=>o544 g u5 u2 p
 have u14:=t fun p=>o1370 g u5 u2 p u4
 have u15:=f fun p=>o1448 g u5 p
 have u16:=f fun p=>o546 g u5 u6 p
 have u17:=t fun p=>o1376 g u5 u6 a2 p
 have u18:=t fun p=>o1394 g u6 u0 u4 p
 have u19:=t fun p=>o854 g u12 p u1 a3
 have u20:=t fun p=>o783 g p u13 u15 a3
 have u21:=t fun p=>o823 g p u13 u15 a3
 have u22:=t fun p=>o839 g p u13 u15 a3
 have u23:=t fun p=>o696 g p u16 u1 a3
 have u24:=t fun p=>o784 g p u16 u1 a3
 have u25:=t fun p=>o840 g p u16 u1 a3
 have u26:=f fun p=>o517 g p u17 u19
 have u27:=f fun p=>o552 g u10 p u19
 have u28:=t fun p=>o1037 g u20 u3 a0 p
 have u29:=t fun p=>o1221 g u21 p u0 u4
 have u30:=t fun p=>o1313 g u22 p u0 u4
 have u31:=t fun p=>o1039 g u20 u3 p u26
 have u32:=f fun p=>o494 g u28 p u19
 have u33:=t fun p=>r8 g p a0 a2 u22 u29 a1 a5
 have u34:=f fun p=>o482 g u8 u30 p
 have u35:=t fun p=>o1074 g u24 u7 p u32
 have u36:=t fun p=>o1419 g u33 p u15 a3
 have u37:=t fun p=>o1414 g u33 u34 p a3
 have u38:=f fun p=>o489 g u8 p u36
 have u39:=f fun p=>o421 g u31 p u37
 have u40:=t fun p=>o103 g p u38 u35
 have u41:=t fun p=>o1081 g u24 p u38 u27
 have u42:=f fun p=>o308 g p u41 u30
 have u43:=t fun p=>o955 g u41 u3 p u11
 have u44:=t fun p=>o948 g u23 u42 p u32
 have u45:=f fun p=>o400 g u43 p u14
 have u46:=f fun p=>o1190 g p u22 u45 a2
 have u47:=t fun p=>o598 g p u3 a0 u46
 have u48:=t fun p=>o710 g u3 a0 u46 p
 have u49:=t fun p=>o1365 g u48 u38 u27 p
 have u50:=t fun p=>o1367 g u48 p u15 a3
 have u51:=t fun p=>o1430 g u18 u49 p a3
 have u52:=t fun p=>o1086 g u44 u50 p u39
 have u53:=t fun p=>o1261 g u28 u50 u45 p
 have u54:=f fun p=>o559 g u14 p u51
 have u55:=f fun p=>o465 g p u53 u37
 have u56:=t fun p=>o1262 g u28 u50 p u54
 have u57:=t fun p=>o962 g u41 u30 p u55
 have u58:=f fun p=>o371 g u52 u56 p
 have u59:=f fun p=>o295 g u47 u57 p
 have u60:=t fun p=>o1390 g u2 u0 u58 p
 have u61:=f fun p=>o234 g p u60 u9
 have u62:=f fun p=>o590 g u60 p u19
 have u63:=f fun p=>o1104 g u40 p u59 u61
 o1334 g u25 u63 a4 u62
private lemma r10 (g:Ctx):T g 6 9 15→T g 2 3 4→T g 0 9 10→F g 5 7 11→T g 10 11 13→F g 6 10 11→F g 13 14 15→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=t fun p=>r5 g p a0 a5 a6 a1
 have u8:=t fun p=>r6 g a0 a1 a6 a5 p
 have u9:=f fun p=>o543 g u4 u2 p
 have u10:=f fun p=>o544 g u4 u2 p
 have u11:=t fun p=>o1370 g u4 u2 p u3
 have u12:=f fun p=>o1448 g u4 p
 have u13:=f fun p=>o322 g p u6 u7
 have u14:=f fun p=>o439 g u6 u7 p
 have u15:=f fun p=>o388 g a1 p u8
 have u16:=t fun p=>o854 g u9 p u1 a6
 have u17:=t fun p=>o823 g p u10 u12 a6
 have u18:=t fun p=>o1390 g u2 u0 u14 p
 have u19:=t fun p=>o1215 g u17 u15 p a3
 have u20:=f fun p=>o590 g u18 p u16
 have u21:=f fun p=>o424 g p u19 u11
 have u22:=t fun p=>o1380 g u4 u5 p u20
 have u23:=t fun p=>o925 g a2 u13 u21 p
 o524 g u23 u22 a4
private lemma r11 (g:Ctx):T g 4 5 8→F g 4 6 9→F g 6 9 15→T g 3 9 11→F g 5 7 11→T g 2 3 4→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1451 g p
 have u4:=f fun p=>o388 g a5 p a0
 have u5:=f fun p=>o453 g p u2 u0
 have u6:=t fun p=>o1370 g u2 u0 p u1
 have u7:=t fun p=>o1215 g a3 u4 p a4
 have u8:=t fun p=>o161 g a0 u6 p
 have u9:=f fun p=>o424 g p u7 u6
 have u10:=f fun p=>o322 g p u3 u8
 have u11:=f fun p=>o91 g u9 u5 p
 o664 g u10 u11 a1 a2
private lemma r12 (g:Ctx):F g 4 6 9→F g 3 6 9→F g 13 14 15→F g 5 7 11→F g 6 10 11→T g 0 9 10→T g 10 11 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>r9 g p a0 a3 a2 a4 a1
 have u4:=f fun p=>o217 g a3 u1 p
 have u5:=f fun p=>o544 g u2 u0 p
 have u6:=f fun p=>o1448 g u2 p
 have u7:=f fun p=>r10 g p u3 a5 a3 a6 a4 a2
 have u8:=t fun p=>o783 g p u5 u6 a2
 have u9:=t fun p=>o790 g p u5 u6 a2
 have u10:=t fun p=>o823 g p u5 u6 a2
 have u11:=f fun p=>r11 g p a0 u7 u10 a3 u3
 have u12:=t fun p=>o1057 g u8 p u11 u4
 have u13:=t fun p=>o1136 g u9 p u11 u4
 have u14:=t fun p=>o1216 g u10 p u11 u4
 r7 g u3 u13 a3 u12 a2 a1 a0 u14 a4
private lemma r13 (g:Ctx):T g 4 6 9→T g 10 11 13→T g 11 12 13→T g 0 9 10→F g 5 7 11→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=t fun p=>o1304 g a0 u1 p a4
 have u7:=t fun p=>o1307 g a0 u1 p u2
 have u8:=t fun p=>o1370 g u3 u1 p u2
 have u9:=f fun p=>o322 g p u5 u7
 have u10:=f fun p=>o439 g u5 u7 p
 have u11:=f fun p=>o424 g p u6 u8
 have u12:=t fun p=>o1390 g u1 u0 u10 p
 have u13:=t fun p=>o925 g a3 u9 u11 p
 have u14:=f fun p=>o590 g u12 p a2
 have u15:=f fun p=>o524 g u13 p a1
 o1380 g u3 u4 u15 u14
private lemma r14 (g:Ctx):F g 9 10 11→F g 5 7 11→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o256 g p a0 u2
 have u8:=f fun p=>o543 g u5 u2 p
 have u9:=f fun p=>o544 g u5 u2 p
 have u10:=t fun p=>o1370 g u5 u2 p u4
 have u11:=f fun p=>o1448 g u5 p
 have u12:=t fun p=>o207 g u5 u7 p
 have u13:=t fun p=>o854 g u8 p u1 a2
 have u14:=t fun p=>o695 g p u9 u11 a2
 have u15:=t fun p=>o783 g p u9 u11 a2
 have u16:=t fun p=>o853 g a0 p u11 a2
 have u17:=t fun p=>o34 g p a0 u14
 have u18:=t fun p=>o67 g p a0 u15
 have u19:=f fun p=>o550 g u12 p u16
 have u20:=f fun p=>r13 g p u16 u13 u17 a1
 have u21:=t fun p=>r12 g u20 p a2 a1 u19 u17 u16
 have u22:=t fun p=>o1202 g u21 u2 p a1
 have u23:=f fun p=>o400 g p u22 u10
 have u24:=f fun p=>o497 g u22 u10 p
 have u25:=t fun p=>o1006 g u18 u3 u23 p
 have u26:=t fun p=>o1390 g u2 u0 u24 p
 have u27:=f fun p=>o505 g u25 p u16
 have u28:=f fun p=>o590 g u26 p u13
 o1380 g u5 u6 u27 u28
private lemma r15 (g:Ctx):F g 4 6 9→F g 5 7 11→T g 4 9 11→F g 6 9 10→F g 9 10 15→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=f fun p=>o173 g a0 a3 p
 have u6:=t fun p=>o765 g p a0 a3 a4
 have u7:=t fun p=>o796 g p a0 a3 a4
 have u8:=t fun p=>o1313 g a2 p u0 u3
 have u9:=f fun p=>o496 g p u4 u1
 have u10:=t fun p=>o1370 g u4 u1 p u3
 have u11:=f fun p=>o172 g u5 a3 p
 have u12:=f fun p=>o332 g p u7 u8
 have u13:=t fun p=>o955 g u6 u2 p u9
 have u14:=t fun p=>o672 g u12 p u11 a4
 have u15:=f fun p=>o400 g u13 p u10
 o1190 g u14 a2 u15 a1
private lemma r16 (g:Ctx):F g 5 7 11→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1446 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=t fun p=>r14 g p a0 a1
 have u7:=f fun p=>o521 g p u3 u0
 have u8:=f fun p=>o544 g u3 u0 p
 have u9:=t fun p=>o1370 g u3 u0 p u2
 have u10:=f fun p=>o1448 g u3 p
 have u11:=t fun p=>o1376 g u3 u4 a0 p
 have u12:=f fun p=>o540 g u3 p u6
 have u13:=t fun p=>o839 g p u8 u10 a1
 have u14:=f fun p=>o1435 g p u8 u10 a1
 have u15:=f fun p=>o447 g u5 p u11
 have u16:=t fun p=>r15 g p a0 u13 u12 u14
 have u17:=t fun p=>o1304 g u16 u0 p a0
 have u18:=t fun p=>o1307 g u16 u0 p u2
 have u19:=f fun p=>o424 g p u17 u9
 have u20:=f fun p=>o478 g p u17 u9
 have u21:=f fun p=>o322 g p u5 u18
 have u22:=t fun p=>o697 g u1 p u20 u7
 have u23:=f fun p=>o865 g p u21 u19 u7
 have u24:=f fun p=>o393 g u22 p u18
 have u25:=t fun p=>o678 g u23 p u12 u14
 o1200 g u25 u0 u24 u15
private lemma r17 (g:Ctx):T g 2 4 6→F g 6 7 10→T g 11 12 13→T g 1 2 5→T g 10 11 13→T g 4 6 11→T g 4 6 10→F g 2 5 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1103 g a0 a6 a7 p
 have u6:=t fun p=>o1394 g u4 u0 u2 p
 have u7:=f fun p=>o562 g u5 p a4
 have u8:=f fun p=>o574 g p u6 a2
 have u9:=t fun p=>o1396 g u4 a1 u7 p
 have u10:=t fun p=>o1125 g a0 a5 p u8
 have u11:=f fun p=>o590 g p u9 a2
 have u12:=f fun p=>o354 g a3 u10 p
 o1372 g u3 u1 u12 u11
private lemma r18 (g:Ctx):T g 2 3 4→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r16 g p a1
 have u9:=f fun p=>o247 g u0 u4 p
 have u10:=t fun p=>o208 g u5 u2 p
 have u11:=f fun p=>o543 g u5 u2 p
 have u12:=f fun p=>o544 g u5 u2 p
 have u13:=f fun p=>o1448 g u5 p
 have u14:=f fun p=>o546 g u5 u6 p
 have u15:=t fun p=>o854 g u11 p u1 a1
 have u16:=t fun p=>o839 g p u12 u13 a1
 have u17:=t fun p=>o847 g u9 p u13 a1
 have u18:=f fun p=>o1435 g p u12 u13 a1
 have u19:=t fun p=>o696 g p u14 u1 a1
 have u20:=t fun p=>o824 g p u14 u1 a1
 have u21:=f fun p=>o552 g u10 p u15
 have u22:=f fun p=>o566 g u8 p u15
 have u23:=t fun p=>o1313 g u16 p u0 u4
 have u24:=f fun p=>o448 g u7 p u17
 have u25:=f fun p=>o463 g p u8 u17
 have u26:=f fun p=>o390 g a0 p u23
 have u27:=t fun p=>o950 g u19 p u24 u22
 have u28:=t fun p=>o1254 g u20 p u24 u22
 have u29:=f fun p=>o1321 g p u6 u24 u22
 have u30:=t fun p=>o92 g p u25 u7
 have u31:=t fun p=>o1253 g u20 u26 p u21
 have u32:=f fun p=>o393 g a0 u28 p
 have u33:=f fun p=>o394 g a0 u28 p
 have u34:=t fun p=>o796 g u26 u29 p u18
 have u35:=t fun p=>o207 g u5 u34 p
 have u36:=f fun p=>o540 g u5 u34 p
 have u37:=t fun p=>o853 g u36 p u13 a1
 have u38:=f fun p=>o550 g u35 p u37
 have u39:=t fun p=>o183 g p u38 u31
 have u40:=f fun p=>r3 g p u33 u38 u31 a1 u32
 have u41:=f fun p=>o167 g u39 p u33
 have u42:=t fun p=>o746 g p u26 u29 u40
 have u43:=f fun p=>o1296 g p u26 u29 u40
 have u44:=t fun p=>o957 g u42 u28 p u25
 have u45:=f fun p=>r17 g p u41 u15 u44 u37 u31 u39 u25
 have u46:=t fun p=>o664 g p u45 u29 u40
 have u47:=t fun p=>o730 g p u45 u29 u40
 have u48:=t fun p=>o25 g u46 u27 p
 have u49:=f fun p=>o291 g p u47 u30
 have u50:=f fun p=>o330 g u48 p u17
 have u51:=t fun p=>o608 g u49 u3 p u43
 o1140 g u51 u20 u50 u22
private lemma r19 (g:Ctx):T g 3 4 9→T g 10 11 13→F g 6 7 10→T g 11 12 13→T g 2 3 5→F g 3 5 7→T g 4 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=f fun p=>o586 g u1 p a1
 have u7:=t fun p=>o1394 g u5 u0 u3 p
 have u8:=t fun p=>o196 g p u6 a6
 have u9:=f fun p=>o574 g p u7 a3
 have u10:=t fun p=>o1172 g a0 u8 a5 p
 have u11:=t fun p=>o1191 g a0 a6 p u9
 have u12:=f fun p=>o562 g u10 p a1
 have u13:=f fun p=>o401 g a4 u11 p
 have u14:=t fun p=>o1396 g u5 a2 u12 p
 have u15:=t fun p=>o1372 g u4 u2 u13 p
 o590 g u15 u14 a3
private lemma r20 (g:Ctx):F g 8 10 11→T g 3 7 8→F g 6 11 12→T g 3 4 6→F g 5 8 11→T g 4 6 7→T g 2 3 5→T g 1 9 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1390 g u1 u0 p a0
 have u5:=t fun p=>o1372 g u3 u1 p a0
 have u6:=f fun p=>o413 g p a1 u4
 have u7:=f fun p=>o401 g a6 p u5
 have u8:=f fun p=>o961 g p a5 u2 u6
 have u9:=f fun p=>o1188 g a3 p u7 a4
 o1081 g a7 u8 u9 a2
private lemma r21 (g:Ctx):T g 10 11 13→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>o1451 g p
 have u9:=t fun p=>r16 g p a1
 have u10:=f fun p=>r18 g p a1
 have u11:=f fun p=>o586 g u1 p a0
 have u12:=f fun p=>o247 g u0 u5 p
 have u13:=t fun p=>o208 g u6 u3 p
 have u14:=f fun p=>o543 g u6 u3 p
 have u15:=f fun p=>o544 g u6 u3 p
 have u16:=t fun p=>o1370 g u6 u3 p u5
 have u17:=f fun p=>o1448 g u6 p
 have u18:=f fun p=>o546 g u6 u7 p
 have u19:=t fun p=>o1394 g u7 u0 u5 p
 have u20:=t fun p=>o256 g p u11 u3
 have u21:=t fun p=>o854 g u14 p u2 a1
 have u22:=t fun p=>o783 g p u15 u17 a1
 have u23:=t fun p=>o839 g p u15 u17 a1
 have u24:=t fun p=>o847 g u12 p u17 a1
 have u25:=t fun p=>o784 g p u18 u2 a1
 have u26:=t fun p=>o840 g p u18 u2 a1
 have u27:=t fun p=>o207 g u6 u20 p
 have u28:=f fun p=>o552 g u13 p u21
 have u29:=f fun p=>o566 g u9 p u21
 have u30:=f fun p=>o574 g p u19 u21
 have u31:=t fun p=>o1037 g u22 u4 u10 p
 have u32:=t fun p=>o1063 g u22 p u0 u5
 have u33:=t fun p=>o1313 g u23 p u0 u5
 have u34:=f fun p=>o448 g u8 p u24
 have u35:=f fun p=>o503 g p u9 u24
 have u36:=f fun p=>o550 g u27 p a0
 have u37:=f fun p=>o1321 g p u7 u34 u29
 have u38:=t fun p=>o964 g u32 u4 p u35
 have u39:=t fun p=>o698 g u4 u10 p u37
 have u40:=f fun p=>o480 g u39 u33 p
 have u41:=f fun p=>r19 g p a0 u40 u21 u38 u35 u23
 have u42:=t fun p=>o710 g u4 u10 u41 p
 have u43:=t fun p=>o1366 g u42 u34 u29 p
 have u44:=t fun p=>o1367 g u42 p u17 a1
 have u45:=t fun p=>o1430 g u19 u43 p a1
 have u46:=f fun p=>o559 g u16 p u45
 have u47:=t fun p=>o1262 g u31 u44 p u46
 have u48:=t fun p=>r20 g p u47 u28 u39 u30 u33 u38 u25
 have u49:=f fun p=>o590 g u48 p u21
 have u50:=t fun p=>o1334 g u26 p u36 u49
 have u51:=t fun p=>o1396 g u7 u40 p u49
 have u52:=t fun p=>o1169 g u39 u50 u35 p
 o562 g u52 u51 a0
private lemma r22 (g:Ctx):F g 13 14 15→False:=
 fun a0=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r16 g p a0
 have u9:=f fun p=>r18 g p a0
 have u10:=f fun p=>r21 g p a0
 have u11:=f fun p=>o247 g u0 u4 p
 have u12:=f fun p=>o543 g u5 u2 p
 have u13:=f fun p=>o544 g u5 u2 p
 have u14:=f fun p=>o1448 g u5 p
 have u15:=f fun p=>o546 g u5 u6 p
 have u16:=t fun p=>o854 g u12 p u1 a0
 have u17:=t fun p=>o839 g p u13 u14 a0
 have u18:=t fun p=>o847 g u11 p u14 a0
 have u19:=t fun p=>o853 g p u10 u14 a0
 have u20:=f fun p=>o1435 g p u13 u14 a0
 have u21:=t fun p=>o840 g p u15 u1 a0
 have u22:=f fun p=>o566 g u8 p u16
 have u23:=t fun p=>o1313 g u17 p u0 u4
 have u24:=f fun p=>o448 g u7 p u18
 have u25:=f fun p=>o540 g u5 p u19
 have u26:=f fun p=>o1321 g p u6 u24 u22
 have u27:=t fun p=>o765 g p u26 u25 u20
 have u28:=f fun p=>o1364 g p u26 u25 u20
 have u29:=t fun p=>o961 g u27 u23 u3 p
 have u30:=t fun p=>o710 g u3 u9 p u28
 have u31:=f fun p=>o420 g u29 p u18
 o1233 g u30 u21 u31 u22
private lemma r23 (g:Ctx):F g 0 1 2→F g 9 10 15→F g 6 9 10→T g 0 4 6→F g 2 3 4→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1446 g p
 have u2:=t fun p=>o601 g a0 u1 a4 p
 have u3:=t fun p=>o866 g a3 a0 u1 p
 have u4:=t fun p=>o1293 g u2 p a2 a1
 o409 g u3 u4 u0
private lemma r24 (g:Ctx):F g 9 10 15→T g 1 4 6→F g 12 13 15→F g 6 9 10→F g 4 6 9→T g 5 7 11→F g 3 5 7→T g 4 6 7→T g 2 5 8→F g 2 3 4→F g 3 7 10→F g 10 13 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 _a10 _a11=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1446 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1450 g p
 have u4:=t fun p=>o687 g p a4 a3 a0
 have u5:=f fun p=>o1368 g p a4 a3 a0
 have u6:=f fun p=>o377 g a1 a7 p
 have u7:=t fun p=>o255 g a3 p u0
 have u8:=f fun p=>o1448 g u2 p
 have u9:=t fun p=>r23 g p a0 a3 u4 a9
 have u10:=t fun p=>o715 g u1 a9 p u5
 have u11:=t fun p=>o251 g u6 p u0
 have u12:=t fun p=>o253 g u6 p u7
 have u13:=f fun p=>o295 g u9 p a8
 have u14:=t fun p=>o962 g a1 a7 u13 p
 have u15:=f fun p=>o457 g u14 p u11
 have u16:=f fun p=>o459 g u14 p u12
 have u17:=f fun p=>o463 g u14 a5 p
 have u18:=t fun p=>o811 g a6 u15 p a0
 have u19:=t fun p=>o1267 g u10 a6 u16 p
 have u20:=f fun p=>o1421 g u18 p u17 u8
 have u21:=t fun p=>o831 g a4 a3 u20 p
 have u22:=t fun p=>o1268 g u10 p a3 u20
 have u23:=t fun p=>o1425 g u19 u21 p a2
 have u24:=t fun p=>o1242 g u22 u3 a6 p
 o464 g u14 u24 u23
private lemma r25 (g:Ctx):T g 2 5 7→T g 9 10 15→F g 6 9 10→F g 12 13 15→F g 3 5 7→T g 3 4 9→F g 2 3 4→F g 4 6 9→T g 5 7 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o78 g p a4 a0
 have u6:=f fun p=>o325 g p a0 a8
 have u7:=f fun p=>o463 g a0 a8 p
 have u8:=f fun p=>o247 g u0 u2 p
 have u9:=f fun p=>o1448 g u3 p
 have u10:=f fun p=>o546 g u3 u4 p
 have u11:=t fun p=>o80 g p a4 u5
 have u12:=t fun p=>o251 g u8 p u1
 have u13:=f fun p=>o1405 g p u8 u7 u9
 have u14:=f fun p=>o1413 g p u8 u7 u9
 have u15:=f fun p=>o22 g p u11 u6
 have u16:=f fun p=>o457 g a0 p u12
 have u17:=f fun p=>o179 g a7 u13 p
 have u18:=f fun p=>o184 g u17 u14 p
 have u19:=t fun p=>o654 g u15 a6 p u18
 have u20:=t fun p=>o1178 g u19 a4 u16 p
 have u21:=f fun p=>o1421 g u20 p u7 u9
 have u22:=t fun p=>o1424 g u20 a1 p a3
 have u23:=f fun p=>o464 g a0 p u22
 have u24:=f fun p=>o1226 g a5 p a4 u23
 have u25:=f fun p=>o1242 g p u4 a4 u23
 have u26:=f fun p=>o1369 g p u24 u10 a3
 have u27:=f fun p=>o1268 g p u25 a2 u21
 o655 g u15 a6 u27 u26
private lemma r26 (g:Ctx):F g 3 6 9→F g 0 1 2→F g 4 6 9→T g 4 6 7→T g 3 4 9→F g 7 11 12→T g 2 3 7→T g 3 9 12→T g 3 4 15→F g 6 9 10→T g 3 4 14→False:=
 fun a0 a1 a2 a3 a4 a5 _a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1443 g p
 have u3:=f fun p=>o1444 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=f fun p=>o141 g a0 a9 p
 have u9:=t fun p=>o1268 g a10 a0 a9 p
 have u10:=t fun p=>o1167 g a4 p u0 u1
 have u11:=f fun p=>o1 g a1 u4 p
 have u12:=f fun p=>o247 g u0 u5 p
 have u13:=f fun p=>o1448 g u6 p
 have u14:=f fun p=>o546 g u6 u7 p
 have u15:=f fun p=>o140 g u8 a9 p
 have u16:=f fun p=>o589 g u2 u9 p
 have u17:=t fun p=>o621 g u11 p a0 a9
 have u18:=t fun p=>o605 g a1 u4 p u15
 have u19:=t fun p=>o1295 g a8 u8 p u16
 have u20:=t fun p=>o58 g u17 u10 p
 have u21:=t fun p=>o1140 g u18 a7 p a5
 have u22:=t fun p=>o1413 g u19 u12 p u13
 have u23:=f fun p=>o360 g p u21 u22
 have u24:=f fun p=>o375 g u20 p u22
 have u25:=f fun p=>o878 g p a3 a1 u23
 have u26:=f fun p=>o1233 g a4 p u24 a5
 have u27:=f fun p=>o32 g u25 a2 p
 o691 g u27 u26 u14 u3
private lemma r27 (g:Ctx):T g 1 4 6→T g 2 5 8→F g 4 6 9→F g 7 11 12→T g 4 6 7→T g 3 4 9→F g 12 13 15→F g 2 3 4→F g 6 9 10→F g 3 5 7→F g 10 13 14→T g 7 10 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=t fun p=>o1443 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=f fun p=>o377 g a0 a4 p
 have u7:=f fun p=>o173 g a2 a8 p
 have u8:=t fun p=>o961 g a0 a4 u3 p
 have u9:=f fun p=>o1448 g u4 p
 have u10:=f fun p=>o546 g u4 u5 p
 have u11:=t fun p=>o1376 g u4 u5 p a3
 have u12:=f fun p=>o416 g u8 p a11
 have u13:=t fun p=>r24 g p a0 a6 a8 a2 u11 a9 a4 a1 a7 u12 a10
 have u14:=f fun p=>r25 g p u13 a8 a6 a9 a5 a7 a2 u11
 have u15:=t fun p=>o962 g a0 a4 p u14
 have u16:=f fun p=>o295 g p u15 a1
 have u17:=t fun p=>o600 g u16 u3 a7 p
 have u18:=t fun p=>o601 g u16 u3 a7 p
 have u19:=t fun p=>o1274 g u17 p u10 u1
 have u20:=t fun p=>r26 g p u16 a2 a4 a5 a3 u8 u19 u18 a8 u17
 have u21:=f fun p=>o409 g p u20 u2
 have u22:=t fun p=>o1244 g u20 u5 p a3
 have u23:=f fun p=>o866 g p u16 u3 u21
 have u24:=f fun p=>o420 g u8 u22 p
 have u25:=t fun p=>o686 g u23 a2 a8 p
 have u26:=f fun p=>o1413 g p u6 u24 u9
 have u27:=f fun p=>o589 g u0 u25 p
 o689 g u23 u7 u26 u27
private lemma r28 (g:Ctx):T g 2 3 5→F g 7 11 12→F g 4 6 9→F g 6 9 10→T g 4 6 7→T g 3 4 9→F g 12 13 15→F g 2 3 4→F g 10 13 14→T g 7 10 11→T g 3 5 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>o173 g a2 a3 p
 have u9:=t fun p=>o82 g a0 a10 p
 have u10:=f fun p=>o316 g p a0 a10
 have u11:=f fun p=>o247 g u0 u4 p
 have u12:=t fun p=>o1370 g u5 u3 p u4
 have u13:=f fun p=>o1448 g u5 p
 have u14:=t fun p=>o259 g a3 p u6
 have u15:=f fun p=>o546 g u5 u6 p
 have u16:=t fun p=>o81 g u9 a10 p
 have u17:=f fun p=>o400 g a0 p u12
 have u18:=f fun p=>o588 g u1 u14 p
 have u19:=f fun p=>r27 g p u16 a2 a1 a4 a5 a6 a7 a3 u17 a8 a9
 have u20:=f fun p=>o64 g u19 a2 p
 have u21:=t fun p=>o631 g p u19 a2 a3
 have u22:=t fun p=>o764 g u19 a2 a3 p
 have u23:=t fun p=>o775 g u20 p u15 u2
 have u24:=f fun p=>o589 g u1 u22 p
 have u25:=t fun p=>o1233 g a5 u23 p a1
 have u26:=t fun p=>o769 g u19 u8 p u24
 have u27:=t fun p=>o1413 g u26 u11 p u13
 have u28:=f fun p=>o420 g p u25 u27
 have u29:=f fun p=>o448 g u7 p u27
 have u30:=f fun p=>o869 g u21 p u10 u28
 have u31:=f fun p=>o879 g p a4 u10 u28
 have u32:=f fun p=>o1084 g p u30 u29 a1
 have u33:=f fun p=>o910 g p u31 a2 a3
 o648 g u33 u32 u18 u2
private lemma r29 (g:Ctx):F g 7 11 12→F g 4 6 9→F g 6 9 10→T g 4 6 7→T g 3 4 9→F g 12 13 15→F g 2 3 4→F g 10 13 14→T g 7 10 11→T g 3 5 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=f fun p=>o173 g a1 a2 p
 have u8:=f fun p=>r28 g p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
 have u9:=f fun p=>o37 g u3 a6 p
 have u10:=f fun p=>o247 g u0 u4 p
 have u11:=f fun p=>o496 g p u5 u2
 have u12:=f fun p=>o1448 g u5 p
 have u13:=t fun p=>o1376 g u5 u6 p a0
 have u14:=t fun p=>o728 g u9 p a1 a2
 have u15:=f fun p=>o955 g p u3 u8 u11
 have u16:=t fun p=>o1087 g u14 a3 u8 p
 have u17:=t fun p=>o764 g u15 a1 a2 p
 have u18:=f fun p=>o503 g u16 u13 p
 have u19:=f fun p=>o589 g u1 u17 p
 have u20:=f fun p=>o1413 g p u10 u18 u12
 o769 g u15 u7 u20 u19
private lemma r30 (g:Ctx):T g 1 10 11→F g 2 3 5→T g 3 7 8→T g 0 1 4→F g 3 7 11→F g 4 5 7→F g 5 7 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1446 g p
 have u1:=t fun p=>o1066 g a0 p a5 a6
 have u2:=t fun p=>o1065 g a0 u0 p a4
 have u3:=t fun p=>o856 g a3 u1 p a1
 o320 g u3 u2 a2
private lemma r31 (g:Ctx):F g 4 6 9→T g 3 4 9→F g 10 11 13→F g 6 9 10→T g 4 9 11→T g 11 12 13→T g 4 6 7→F g 2 3 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=f fun p=>o173 g a0 a3 p
 have u8:=t fun p=>o830 g a0 a3 p a2
 have u9:=f fun p=>o284 g p a5 a2
 have u10:=f fun p=>o1300 g a6 p a0 a3
 have u11:=f fun p=>o37 g u3 a7 p
 have u12:=t fun p=>o1193 g a1 a4 p u4
 have u13:=f fun p=>o157 g p u5 a0
 have u14:=f fun p=>o496 g p u5 u2
 have u15:=t fun p=>o1370 g u5 u2 p u4
 have u16:=f fun p=>o1448 g u5 p
 have u17:=t fun p=>o1394 g u6 u0 u4 p
 have u18:=f fun p=>o172 g u7 a3 p
 have u19:=f fun p=>o587 g u1 u8 p
 have u20:=t fun p=>o1396 g u6 u10 p u9
 have u21:=t fun p=>o728 g u11 p a0 a3
 have u22:=t fun p=>o118 g p u13 a1
 have u23:=f fun p=>o574 g p u17 a5
 have u24:=f fun p=>o595 g u17 a5 p
 have u25:=f fun p=>o285 g u19 u16 p
 have u26:=f fun p=>o321 g p u21 a6
 have u27:=f fun p=>o478 g u22 p u15
 have u28:=t fun p=>o1191 g a1 a4 p u23
 have u29:=t fun p=>r29 g p a0 a3 a6 a1 u24 a7 u25 u20 u28
 have u30:=f fun p=>o517 g p u29 a5
 have u31:=f fun p=>o566 g p u29 a5
 have u32:=t fun p=>o1190 g a1 a4 p u31
 have u33:=f fun p=>o400 g p u32 u15
 have u34:=f fun p=>o955 g p u3 u33 u14
 have u35:=t fun p=>o631 g p u34 a0 a3
 have u36:=f fun p=>o1004 g p u34 a0 a3
 have u37:=f fun p=>r30 g p u33 u12 u35 u30 u27 u31
 have u38:=t fun p=>o647 g p u37 a2 u16
 have u39:=t fun p=>o16 g p u36 u38
 have u40:=t fun p=>o909 g u38 u26 p u18
 have u41:=t fun p=>o861 g u39 p u33 u14
 have u42:=t fun p=>o1129 g u40 a4 p u30
 o320 g u41 u42 u12
private lemma r32 (g:Ctx):T g 3 5 7→F g 4 9 10→T g 4 6 15→F g 7 11 13→F g 12 13 15→T g 4 6 14→F g 4 5 7→T g 4 6 10→T g 5 7 12→T g 7 10 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=f fun p=>o504 g a0 a8 p
 have u5:=f fun p=>o501 g a0 p a9
 have u6:=f fun p=>o247 g u0 u2 p
 have u7:=f fun p=>o1448 g u3 p
 have u8:=t fun p=>o1345 g a5 a6 u5 p
 have u9:=t fun p=>o251 g u6 p u1
 have u10:=f fun p=>o1425 g u8 p u4 a4
 have u11:=f fun p=>o500 g a0 p u9
 have u12:=t fun p=>o1363 g a2 a1 p u10
 have u13:=t fun p=>o1302 g a7 a6 u11 p
 o1421 g u13 u12 a3 u7
private lemma r33 (g:Ctx):F g 9 10 14→T g 4 6 14→F g 12 13 15→F g 4 5 7→T g 5 7 12→T g 7 10 11→F g 1 2 5→F g 6 9 10→F g 0 1 6→F g 4 9 10→T g 4 6 15→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1451 g p
 have u4:=t fun p=>o639 g a8 p a7 a0
 have u5:=t fun p=>o1363 g a10 a9 a0 p
 have u6:=t fun p=>o256 g a7 p u1
 have u7:=f fun p=>o247 g u0 u2 p
 have u8:=t fun p=>o251 g u7 p u1
 have u9:=f fun p=>o442 g u3 p u8
 have u10:=t fun p=>o1346 g a1 u9 p a0
 have u11:=f fun p=>o560 g p u10 u6
 have u12:=t fun p=>o979 g u4 a6 p u11
 have u13:=f fun p=>o459 g u12 p a5
 have u14:=f fun p=>o464 g u12 a4 p
 have u15:=t fun p=>o1345 g a1 a3 u13 p
 o1425 g u15 u5 u14 a2
private lemma r34 (g:Ctx):T g 3 4 9→F g 6 9 10→F g 2 3 4→T g 11 12 13→F g 10 11 13→T g 4 9 11→T g 4 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1443 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>o1451 g p
 have u9:=f fun p=>o492 g a0 a5 p
 have u10:=t fun p=>r31 g p a0 a4 a1 a5 a3 a6 a2
 have u11:=f fun p=>o243 g u0 u1 p
 have u12:=t fun p=>o255 g a1 p u3
 have u13:=t fun p=>o256 g a1 p u3
 have u14:=f fun p=>o247 g u0 u5 p
 have u15:=f fun p=>o521 g p u6 u3
 have u16:=t fun p=>o1370 g u6 u3 p u5
 have u17:=f fun p=>o1448 g u6 p
 have u18:=t fun p=>o1394 g u7 u0 u5 p
 have u19:=t fun p=>o122 g a0 u10 p
 have u20:=t fun p=>o177 g u10 u7 p
 have u21:=f fun p=>o485 g p u10 u3
 have u22:=t fun p=>o1307 g u10 u3 p u5
 have u23:=t fun p=>o1395 g u7 u11 p u9
 have u24:=f fun p=>o491 g a0 p u13
 have u25:=t fun p=>o253 g u14 p u12
 have u26:=t fun p=>o697 g u4 a2 p u15
 have u27:=f fun p=>o574 g p u18 a3
 have u28:=f fun p=>o595 g u18 a3 p
 have u29:=f fun p=>o409 g p u19 u3
 have u30:=t fun p=>o176 g u20 u7 p
 have u31:=t fun p=>o597 g p u4 a2 u21
 have u32:=t fun p=>o699 g u4 a2 u21 p
 have u33:=t fun p=>o701 g u4 a2 u21 p
 have u34:=t fun p=>o702 g u4 a2 u21 p
 have u35:=t fun p=>o105 g u8 u22 p
 have u36:=f fun p=>o444 g u8 p u25
 have u37:=f fun p=>o478 g u26 p u16
 have u38:=t fun p=>o1191 g a0 a5 p u27
 have u39:=t fun p=>o1305 g u10 u3 p u27
 have u40:=t fun p=>o1304 g u10 u3 u37 p
 have u41:=t fun p=>o1319 g u10 u7 u37 p
 have u42:=t fun p=>o95 g u35 u39 p
 have u43:=f fun p=>o566 g u40 p a3
 have u44:=f fun p=>o295 g u31 p u42
 have u45:=t fun p=>o1321 g u10 u7 p u43
 have u46:=f fun p=>o448 g u8 u45 p
 have u47:=t fun p=>o778 g p u14 u46 u17
 have u48:=f fun p=>o1413 g p u14 u46 u17
 have u49:=f fun p=>r32 g p u24 u34 u46 u28 u33 u37 u32 u41 u25
 have u50:=t fun p=>o723 g u4 u29 p u48
 have u51:=t fun p=>o964 g u47 u4 p u49
 have u52:=f fun p=>o316 g p u51 u38
 have u53:=f fun p=>o860 g p u52 a2 u21
 have u54:=t fun p=>r33 g p u33 u28 u37 u41 u25 u44 a1 u53 u24 u34
 have u55:=f fun p=>o589 g u2 u54 p
 have u56:=f fun p=>o1421 g p u54 u46 u17
 have u57:=t fun p=>o642 g u53 p u48 u55
 have u58:=t fun p=>o1362 g u34 u36 p u55
 have u59:=t fun p=>o1181 g u50 u49 p u56
 have u60:=t fun p=>o1036 g u57 u12 u44 p
 have u61:=f fun p=>o457 g p u59 u23
 have u62:=f fun p=>o469 g u60 p a3
 have u63:=t fun p=>o1003 g u57 u44 u61 p
 have u64:=t fun p=>o1229 g a0 u30 p u62
 have u65:=t fun p=>o1385 g u63 u58 p u17
 o404 g u51 u64 u65
private lemma r35 (g:Ctx):F g 6 9 10→F g 2 3 4→T g 11 12 13→F g 10 11 13→T g 4 9 11→T g 4 6 7→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>r34 g p a0 a1 a2 a3 a4 a5
 have u9:=t fun p=>o255 g a0 p u2
 have u10:=t fun p=>o256 g a0 p u2
 have u11:=f fun p=>o247 g u0 u4 p
 have u12:=f fun p=>o521 g p u5 u2
 have u13:=t fun p=>o1370 g u5 u2 p u4
 have u14:=f fun p=>o1448 g u5 p
 have u15:=t fun p=>o257 g a0 p u6
 have u16:=t fun p=>o1394 g u6 u0 u4 p
 have u17:=t fun p=>o706 g u3 a1 u8 p
 have u18:=f fun p=>o977 g p u3 a1 u8
 have u19:=f fun p=>o532 g p u1 u10
 have u20:=t fun p=>o253 g u11 p u9
 have u21:=t fun p=>o697 g u3 a1 p u12
 have u22:=f fun p=>o574 g p u16 a2
 have u23:=f fun p=>o595 g u16 a2 p
 have u24:=t fun p=>o172 g p a0 u17
 have u25:=t fun p=>o704 g u3 a1 p u19
 have u26:=f fun p=>o444 g u7 p u20
 have u27:=f fun p=>o478 g u21 p u13
 have u28:=t fun p=>o1312 g u17 u10 p u22
 have u29:=t fun p=>o173 g p a0 u24
 have u30:=f fun p=>o344 g p u24 u9
 have u31:=f fun p=>o487 g p u24 u9
 have u32:=t fun p=>o190 g u26 p u17
 have u33:=t fun p=>o1309 g u24 u9 u27 p
 have u34:=t fun p=>o1325 g u24 u15 u27 p
 have u35:=t fun p=>o117 g u25 u28 p
 have u36:=f fun p=>o560 g p u32 u10
 have u37:=f fun p=>o566 g u33 p a2
 have u38:=t fun p=>o1321 g u29 u6 p u37
 have u39:=f fun p=>o448 g u7 u38 p
 have u40:=f fun p=>o1421 g u32 p u39 u14
 have u41:=t fun p=>o639 g p u18 a0 u40
 have u42:=t fun p=>o779 g u18 a0 u40 p
 have u43:=t fun p=>o10 g p u30 u41
 have u44:=t fun p=>o860 g u41 p a1 u31
 have u45:=f fun p=>o307 g u43 p u28
 have u46:=f fun p=>o316 g u44 p u35
 have u47:=t fun p=>o717 g u3 u46 p u36
 have u48:=f fun p=>o501 g u47 p u20
 have u49:=f fun p=>o504 g u47 u34 p
 have u50:=t fun p=>o762 g u45 u27 u48 p
 o1425 g u50 u42 u49 u23
private lemma r36 (g:Ctx):F g 6 9 14→T g 7 10 12→T g 1 9 10→T g 3 7 8→F g 9 10 12→F g 12 13 15→F g 2 3 5→T g 1 4 5→F g 4 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1446 g p
 have u2:=t fun p=>o1449 g p
 have u3:=f fun p=>o496 g p u2 u0
 have u4:=f fun p=>o955 g p u1 a6 u3
 have u5:=t fun p=>o632 g p u4 a8 a0
 have u6:=t fun p=>o767 g u4 a8 a0 p
 have u7:=t fun p=>o856 g u5 a7 p a6
 have u8:=t fun p=>o1437 g u6 a4 p a5
 have u9:=f fun p=>o320 g u7 p a3
 have u10:=f fun p=>o516 g p a1 u8
 o1007 g a2 u1 u9 u10
private lemma r37 (g:Ctx):T g 3 5 7→F g 2 3 4→F g 10 11 13→T g 11 12 13→T g 6 9 10→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=f fun p=>o284 g p a3 a2
 have u8:=f fun p=>o247 g u0 u4 p
 have u9:=f fun p=>o1388 g a4 p u0 u4
 have u10:=f fun p=>o495 g p u5 a4
 have u11:=f fun p=>o520 g p u5 a4
 have u12:=f fun p=>o541 g u5 a4 p
 have u13:=t fun p=>o1370 g u5 u2 p u4
 have u14:=f fun p=>o1448 g u5 p
 have u15:=f fun p=>o546 g u5 u6 p
 have u16:=t fun p=>o1394 g u6 u0 u4 p
 have u17:=t fun p=>o1380 g u5 u6 p u7
 have u18:=t fun p=>o697 g u3 a1 p u11
 have u19:=t fun p=>o136 g a0 u13 p
 have u20:=f fun p=>o365 g p a0 u13
 have u21:=f fun p=>o400 g p a0 u13
 have u22:=f fun p=>o497 g a0 u13 p
 have u23:=t fun p=>o693 g p u9 a2 u14
 have u24:=t fun p=>o780 g p u9 a2 u14
 have u25:=f fun p=>o595 g u16 a3 p
 have u26:=f fun p=>o478 g u18 p u13
 have u27:=t fun p=>o135 g u19 u13 p
 have u28:=f fun p=>o38 g u3 u20 p
 have u29:=f fun p=>o955 g p u3 u21 u10
 have u30:=f fun p=>o245 g u0 u22 p
 have u31:=t fun p=>o1006 g u24 u3 u21 p
 have u32:=t fun p=>o844 g u30 p a2 u14
 have u33:=t fun p=>o139 g u31 u17 p
 have u34:=f fun p=>o501 g a0 p u32
 have u35:=t fun p=>o138 g u33 u17 p
 have u36:=t fun p=>o1012 g u24 u28 p u34
 have u37:=t fun p=>o1017 g u24 p u26 u34
 have u38:=f fun p=>o1301 g p a4 u26 u34
 have u39:=t fun p=>o1375 g u5 u6 u34 p
 have u40:=f fun p=>o64 g u29 u38 p
 have u41:=t fun p=>o698 g u3 a1 p u38
 have u42:=t fun p=>r36 g p u39 u24 u27 u12 u25 u21 u37 u38
 have u43:=t fun p=>o775 g u40 p u15 u1
 have u44:=t fun p=>o1405 g u42 u8 p u14
 have u45:=t fun p=>o1410 g u42 p a2 u14
 have u46:=f fun p=>o463 g u36 p u44
 have u47:=f fun p=>o487 g u41 p u45
 have u48:=t fun p=>o1332 g u43 u26 u46 p
 have u49:=t fun p=>o922 g u23 p u29 u47
 have u50:=f fun p=>o517 g p u48 a3
 have u51:=t fun p=>o856 g u49 u37 p u21
 have u52:=f fun p=>o148 g p u35 u50
 have u53:=f fun p=>o320 g u51 p u27
 o1007 g u24 u3 u53 u52
private lemma r38 (g:Ctx):F g 3 5 8→F g 2 3 4→F g 10 11 13→T g 3 4 10→F g 5 8 11→T g 4 9 10→F g 5 8 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1446 g p
 have u1:=t fun p=>o1449 g p
 have u2:=f fun p=>o1196 g a3 p a0 a4
 have u3:=f fun p=>o1173 g p a5 a0 a6
 have u4:=f fun p=>o1448 g u1 p
 have u5:=t fun p=>o709 g u0 a1 u3 p
 o1357 g u5 u2 a2 u4
private lemma r39 (g:Ctx):T g 7 11 13→T g 3 4 6→F g 7 11 12→T g 3 7 8→F g 0 2 3→F g 0 3 4→T g 1 9 12→F g 10 11 13→F g 4 6 9→F g 9 10 11→F g 1 2 5→T g 4 6 7→T g 5 7 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=t fun p=>o1451 g p
 have u1:=f fun p=>o463 g p a12 a0
 have u2:=f fun p=>o567 g a12 a0 p
 have u3:=f fun p=>o568 g a12 a0 p
 have u4:=f fun p=>o448 g u0 p a0
 have u5:=f fun p=>o962 g p a11 a10 u1
 have u6:=t fun p=>o693 g p a9 a7 u2
 have u7:=f fun p=>o1436 g p a9 a7 u3
 have u8:=t fun p=>o1082 g a6 p u4 a2
 have u9:=t fun p=>o767 g u5 a8 p u7
 have u10:=t fun p=>o1410 g u9 p a7 u2
 have u11:=f fun p=>o487 g a1 p u10
 have u12:=t fun p=>o922 g u6 p u5 u11
 have u13:=t fun p=>o5 g p a5 u12
 have u14:=t fun p=>o869 g u12 u8 a4 p
 have u15:=f fun p=>o306 g u13 p a3
 have u16:=f fun p=>o420 g u14 p a0
 o1079 g a6 u15 u16 a2
private lemma r40 (g:Ctx):F g 4 6 9→T g 4 9 14→F g 7 11 12→T g 3 7 8→F g 0 2 3→T g 1 9 12→F g 10 11 13→F g 9 10 11→F g 1 2 5→T g 4 6 7→T g 5 7 11→F g 2 3 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=f fun p=>o20 g a4 a11 p
 have u4:=t fun p=>o650 g a4 a11 p a0
 have u5:=f fun p=>o247 g u0 u1 p
 have u6:=f fun p=>o1448 g u2 p
 have u7:=f fun p=>o19 g u3 a11 p
 have u8:=f fun p=>r39 g p u4 a2 a3 a4 u7 a5 a6 a0 a7 a8 a9 a10
 have u9:=f fun p=>o1405 g p u5 u8 u6
 have u10:=t fun p=>o178 g p u9 a1
 o179 g a0 u9 u10
private lemma r41 (g:Ctx):F g 3 4 9→F g 2 3 4→F g 0 2 3→T g 6 9 10→T g 3 7 8→F g 10 11 13→T g 4 6 7→T g 11 12 13→T g 2 5 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>o653 g a2 a1 a0 p
 have u9:=f fun p=>o888 g p a2 a1 a0
 have u10:=f fun p=>o284 g p a7 a5
 have u11:=f fun p=>r37 g p a1 a5 a7 a3
 have u12:=t fun p=>o598 g p u3 a1 a0
 have u13:=f fun p=>o977 g p u3 a1 a0
 have u14:=f fun p=>o247 g u0 u4 p
 have u15:=f fun p=>o1388 g a3 p u0 u4
 have u16:=f fun p=>o452 g p u5 a3
 have u17:=f fun p=>o520 g p u5 a3
 have u18:=f fun p=>o541 g u5 a3 p
 have u19:=t fun p=>o1370 g u5 u2 p u4
 have u20:=f fun p=>o1448 g u5 p
 have u21:=f fun p=>o546 g u5 u6 p
 have u22:=t fun p=>o1394 g u6 u0 u4 p
 have u23:=f fun p=>o295 g u12 p a8
 have u24:=t fun p=>o643 g u9 p u15 u10
 have u25:=t fun p=>o107 g u16 p a8
 have u26:=t fun p=>o649 g a2 a1 p u17
 have u27:=t fun p=>o1357 g u8 p a5 u20
 have u28:=t fun p=>o646 g u9 p u21 u1
 have u29:=t fun p=>o276 g p u10 u22
 have u30:=f fun p=>o595 g u22 a7 p
 have u31:=t fun p=>o1005 g u24 u3 a1 p
 have u32:=f fun p=>o478 g u26 p u19
 have u33:=f fun p=>o470 g u25 p u29
 have u34:=t fun p=>o1195 g u31 u27 u11 p
 have u35:=f fun p=>o244 g u0 u33 p
 have u36:=f fun p=>o566 g u34 p a7
 have u37:=t fun p=>o844 g u35 p a5 u20
 have u38:=t fun p=>r40 g p u8 u36 a4 a2 u28 a5 u15 u23 a6 u34 a1
 have u39:=f fun p=>o444 g u7 p u37
 have u40:=f fun p=>o124 g p u38 a0
 have u41:=t fun p=>o1301 g u38 a3 u32 p
 have u42:=t fun p=>o1321 g u38 u6 p u36
 have u43:=t fun p=>o1320 g u38 u6 u39 p
 have u44:=f fun p=>o860 g p a2 a1 u40
 have u45:=f fun p=>o448 g u7 u42 p
 have u46:=f fun p=>o563 g u41 u43 p
 have u47:=f fun p=>o1405 g p u14 u45 u20
 have u48:=f fun p=>o1437 g p u18 u46 u30
 o640 g u44 u13 u47 u48
private lemma r42 (g:Ctx):T g 4 6 9→F g 2 5 7→T g 11 12 13→F g 9 10 12→T g 2 5 8→T g 5 7 10→F g 2 3 4→F g 0 2 3→F g 7 11 12→F g 4 7 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>o163 g p a5 a9
 have u9:=t fun p=>o652 g a7 a6 p a9
 have u10:=t fun p=>o1299 g a0 p u0 u1
 have u11:=f fun p=>o485 g p a0 u2
 have u12:=t fun p=>o1308 g a0 u2 a9 p
 have u13:=f fun p=>o247 g u0 u4 p
 have u14:=f fun p=>o1448 g u5 p
 have u15:=t fun p=>o177 g a0 u6 p
 have u16:=t fun p=>o259 g p a3 u6
 have u17:=t fun p=>o1320 g a0 u6 a9 p
 have u18:=t fun p=>o1321 g a0 u6 p a8
 have u19:=t fun p=>o1322 g a0 u6 p a3
 have u20:=t fun p=>o1394 g u6 u0 u4 p
 have u21:=t fun p=>o1306 g a0 u2 u8 p
 have u22:=t fun p=>o597 g p u3 a6 u11
 have u23:=t fun p=>o651 g a7 a6 u11 p
 have u24:=f fun p=>o860 g p a7 a6 u11
 have u25:=f fun p=>o501 g p a5 u12
 have u26:=f fun p=>o562 g a5 u12 p
 have u27:=t fun p=>o176 g u15 u6 p
 have u28:=f fun p=>o563 g a5 u17 p
 have u29:=f fun p=>o448 g u7 u18 p
 have u30:=t fun p=>o1189 g u9 u18 p u4
 have u31:=f fun p=>o189 g p u19 a9
 have u32:=f fun p=>o595 g u20 a2 p
 have u33:=f fun p=>o295 g u22 p a4
 have u34:=t fun p=>o638 g u24 p u0 u1
 have u35:=f fun p=>o1405 g p u13 u29 u14
 have u36:=t fun p=>r41 g p a6 a7 u16 u30 u26 u10 a2 a4
 have u37:=f fun p=>o1437 g p a3 u28 u32
 have u38:=t fun p=>o964 g u34 u3 p u25
 have u39:=t fun p=>o640 g u24 p u35 u37
 have u40:=t fun p=>o1361 g u23 u31 p u37
 have u41:=f fun p=>o402 g u38 p u21
 have u42:=t fun p=>o979 g u39 u33 a1 p
 have u43:=t fun p=>o1031 g u39 u2 u33 p
 have u44:=t fun p=>o992 g u39 u16 p u41
 have u45:=t fun p=>o1384 g u42 u40 p u14
 have u46:=f fun p=>o469 g u43 p a2
 have u47:=f fun p=>o368 g u44 p u45
 o1229 g u36 u27 u47 u46
private lemma r43 (g:Ctx):F g 1 4 6→F g 6 9 14→F g 0 2 3→T g 3 4 9→T g 5 7 10→T g 8 10 12→F g 9 10 12→F g 12 13 15→F g 4 6 9→T g 7 10 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1449 g p
 have u2:=t fun p=>o1450 g p
 have u3:=t fun p=>o1451 g p
 have u4:=f fun p=>o64 g a0 a8 p
 have u5:=t fun p=>o632 g p a0 a8 a1
 have u6:=t fun p=>o767 g a0 a8 a1 p
 have u7:=f fun p=>o546 g u1 u2 p
 have u8:=f fun p=>o547 g u1 u2 p
 have u9:=f fun p=>o444 g u3 p a9
 have u10:=t fun p=>o1437 g u6 a6 p a7
 have u11:=t fun p=>o775 g u4 p u7 u0
 have u12:=t fun p=>o282 g u8 p u6
 have u13:=f fun p=>o563 g a4 p u10
 have u14:=f fun p=>o593 g a5 p u12
 have u15:=t fun p=>o1232 g a3 u11 p u13
 have u16:=t fun p=>o773 g p u9 u13 u14
 have u17:=f fun p=>o416 g p u15 a9
 o869 g u5 u16 a2 u17
private lemma r44 (g:Ctx):T g 9 14 15→F g 3 7 10→T g 3 4 14→T g 5 7 10→T g 8 10 12→F g 9 10 12→F g 12 13 15→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1449 g p
 have u1:=t fun p=>o1450 g p
 have u2:=t fun p=>o1437 g a0 a5 p a6
 have u3:=f fun p=>o547 g u0 u1 p
 have u4:=f fun p=>o563 g a3 p u2
 have u5:=t fun p=>o282 g u3 p a0
 have u6:=t fun p=>o1272 g a2 a1 u4 p
 o593 g a4 u6 u5
private lemma r45 (g:Ctx):F g 6 9 14→F g 4 6 9→T g 5 7 10→T g 8 10 12→F g 9 10 12→F g 12 13 15→F g 2 3 4→T g 2 5 8→T g 7 10 11→T g 4 6 7→F g 0 2 3→T g 3 4 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1446 g p
 have u1:=t fun p=>o1450 g p
 have u2:=f fun p=>o459 g p a2 a8
 have u3:=t fun p=>r43 g p a0 a10 a11 a2 a3 a4 a5 a1 a8
 have u4:=t fun p=>o259 g p a4 u1
 have u5:=t fun p=>o961 g u3 a9 u0 p
 have u6:=t fun p=>o962 g u3 a9 p u2
 have u7:=f fun p=>o416 g u5 p a8
 have u8:=f fun p=>o295 g p u6 a7
 have u9:=t fun p=>o600 g u8 u0 a6 p
 have u10:=t fun p=>o601 g u8 u0 a6 p
 have u11:=f fun p=>r44 g p u7 u9 a2 a3 a4 a5
 have u12:=t fun p=>o688 g p a1 a0 u11
 have u13:=t fun p=>o1294 g u10 p a0 u11
 have u14:=t fun p=>o866 g u12 u8 u0 p
 o408 g u14 u13 u4
private lemma r46 (g:Ctx):F g 0 1 2→T g 7 11 13→F g 7 11 12→T g 4 6 7→F g 4 6 9→T g 3 4 9→F g 12 13 15→T g 0 6 7→F g 2 3 4→False:=
 fun a0 a1 a2 a3 a4 a5 _a6 a7 a8=>
 have u0:=f fun p=>o1444 g p
 have u1:=f fun p=>o1446 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1450 g p
 have u4:=t fun p=>o600 g a0 u1 a8 p
 have u5:=t fun p=>o880 g a7 a0 u1 p
 have u6:=f fun p=>o546 g u2 u3 p
 have u7:=f fun p=>o420 g u5 p a1
 have u8:=t fun p=>o1274 g u4 p u6 u0
 have u9:=f fun p=>o1233 g a5 p u7 a2
 have u10:=t fun p=>o691 g p u9 u6 u0
 have u11:=t fun p=>o32 g p a4 u10
 have u12:=t fun p=>o899 g u10 a0 u1 p
 have u13:=t fun p=>o878 g u11 a3 a0 p
 have u14:=t fun p=>o1140 g u12 u8 p a2
 o360 g u13 u14 a1
private lemma r47 (g:Ctx):F g 2 3 4→T g 4 9 11→T g 4 6 7→T g 11 12 13→F g 10 11 13→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1442 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>o1451 g p
 have u9:=f fun p=>o284 g p a3 a4
 have u10:=t fun p=>r35 g p a0 a3 a4 a1 a2
 have u11:=f fun p=>o247 g u0 u5 p
 have u12:=t fun p=>o1370 g u6 u3 p u5
 have u13:=f fun p=>o1448 g u6 p
 have u14:=f fun p=>o546 g u6 u7 p
 have u15:=t fun p=>o1394 g u7 u0 u5 p
 have u16:=t fun p=>o1380 g u6 u7 p u9
 have u17:=f fun p=>o540 g u6 u10 p
 have u18:=f fun p=>o541 g u6 u10 p
 have u19:=f fun p=>r37 g p a0 a4 a3 u10
 have u20:=t fun p=>o201 g u1 u12 p
 have u21:=t fun p=>o276 g p u9 u15
 have u22:=f fun p=>o518 g p u15 a3
 have u23:=f fun p=>o574 g p u15 a3
 have u24:=f fun p=>o595 g u15 a3 p
 have u25:=t fun p=>o1426 g u15 a3 p a4
 have u26:=t fun p=>o196 g p u17 a1
 have u27:=t fun p=>o693 g p u17 a4 u13
 have u28:=t fun p=>o780 g p u17 a4 u13
 have u29:=f fun p=>o538 g u20 p u21
 have u30:=f fun p=>o556 g u12 p u21
 have u31:=f fun p=>o233 g p u16 u23
 have u32:=f fun p=>o151 g p u25 u22
 have u33:=t fun p=>o1005 g u28 u4 a0 p
 have u34:=f fun p=>o244 g u0 u29 p
 have u35:=t fun p=>o929 g u27 p u0 u30
 have u36:=t fun p=>o1019 g u28 p u0 u30
 have u37:=t fun p=>o1008 g u28 u4 p u32
 have u38:=t fun p=>r38 g p a0 a4 u33 u23 u26 u31
 have u39:=t fun p=>o844 g u34 p a4 u13
 have u40:=t fun p=>o964 g u36 u4 p u19
 have u41:=t fun p=>o81 g u37 u38 p
 have u42:=t fun p=>o134 g u19 p u38
 have u43:=f fun p=>o444 g u8 p u39
 have u44:=f fun p=>o316 g p u40 u38
 have u45:=f fun p=>o20 g u44 a0 p
 have u46:=t fun p=>r41 g p a0 u44 u10 u42 a4 a2 a3 u41
 have u47:=f fun p=>o19 g u45 a0 p
 have u48:=t fun p=>o1172 g u46 u26 u19 p
 have u49:=t fun p=>o1190 g u46 a1 u19 p
 have u50:=f fun p=>o459 g p u48 u39
 have u51:=f fun p=>o566 g u49 p a3
 have u52:=f fun p=>r42 g p u50 a3 u18 u41 u48 a0 u44 u51 u43
 have u53:=t fun p=>o123 g p u52 u46
 have u54:=t fun p=>r45 g p u52 u48 u21 u18 u24 a0 u41 u39 a2 u44 u46
 have u55:=t fun p=>o1405 g u54 u11 p u13
 have u56:=t fun p=>o1410 g u54 p a4 u13
 have u57:=t fun p=>r46 g p u55 u51 a2 u52 u46 u24 u35 a0
 have u58:=f fun p=>o487 g u53 p u56
 have u59:=f fun p=>o295 g u57 p u41
 have u60:=f fun p=>o962 g p a2 u59 u50
 have u61:=f fun p=>r39 g u55 u53 u51 u42 u44 u47 p a4 u52 u17 u59 a2 u49
 have u62:=f fun p=>o64 g u60 u52 p
 have u63:=f fun p=>o993 g p u10 u60 u58
 have u64:=t fun p=>o646 g p u61 u14 u2
 have u65:=t fun p=>o775 g u62 p u14 u2
 have u66:=t fun p=>o15 g p u63 u64
 have u67:=t fun p=>o1233 g u46 u65 p u51
 have u68:=t fun p=>o871 g u66 u36 u44 p
 o420 g u68 u67 u55
private lemma r48 (g:Ctx):F g 1 2 5→T g 6 10 11→T g 1 9 10→F g 3 4 6→F g 2 5 7→T g 2 3 4→F g 7 11 12→F g 4 7 11→F g 3 6 9→T g 3 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1444 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1450 g p
 have u4:=f fun p=>o959 g p a9 a0 a4
 have u5:=f fun p=>o546 g u2 u3 p
 have u6:=f fun p=>o61 g u4 a8 p
 have u7:=t fun p=>o759 g u6 p u5 u0
 have u8:=t fun p=>o1254 g u7 p a7 a6
 have u9:=f fun p=>o393 g a5 u8 p
 have u10:=f fun p=>o957 g p u8 a0 a4
 have u11:=f fun p=>o1311 g p a1 u9 u1
 o1014 g a2 u10 a3 u11
private lemma r49 (g:Ctx):T g 6 9 14→T g 1 9 10→F g 3 4 6→F g 6 11 12→F g 5 8 11→T g 3 9 10→F g 5 8 10→T g 2 4 8→T g 0 1 2→F g 2 5 7→T g 2 3 4→F g 7 11 12→F g 3 6 9→F g 10 11 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>o293 g a8 p a7
 have u8:=f fun p=>o247 g u0 u3 p
 have u9:=t fun p=>o1372 g u4 u1 a6 p
 have u10:=f fun p=>o1448 g u4 p
 have u11:=f fun p=>o546 g u4 u5 p
 have u12:=f fun p=>o266 g p u9 u3
 have u13:=t fun p=>o1405 g a0 u8 p u10
 have u14:=t fun p=>o1410 g a0 p a13 u10
 have u15:=t fun p=>o1186 g a5 p u0 u12
 have u16:=f fun p=>o448 g u6 p u13
 have u17:=t fun p=>r48 g p u14 a1 a2 a9 a10 a11 u16 a12 u15
 have u18:=f fun p=>o295 g a8 u17 p
 have u19:=f fun p=>o95 g a7 p u18
 have u20:=f fun p=>o1101 g p a5 u18 a6
 have u21:=f fun p=>o1310 g p u14 u19 a4
 have u22:=t fun p=>o726 g u2 u20 p u11
 have u23:=t fun p=>o1010 g a1 u7 p u21
 have u24:=t fun p=>o1253 g u22 a2 p a3
 o1125 g u23 u24 u18 a4
private lemma r50 (g:Ctx):F g 9 10 12→T g 5 7 10→F g 5 8 11→F g 6 11 12→F g 3 4 6→T g 0 1 2→T g 8 10 12→F g 12 13 15→F g 4 6 9→F g 5 8 10→T g 2 3 4→F g 7 11 12→F g 3 6 9→F g 10 11 13→F g 4 8 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1449 g p
 have u2:=t fun p=>o1450 g p
 have u3:=t fun p=>o1451 g p
 have u4:=t fun p=>o794 g a4 a8 p a0
 have u5:=f fun p=>o215 g a1 p a9
 have u6:=f fun p=>o1448 g u1 p
 have u7:=f fun p=>o547 g u1 u2 p
 have u8:=t fun p=>o1378 g u1 u2 a2 p
 have u9:=f fun p=>o292 g a5 p u3
 have u10:=f fun p=>o540 g u1 u4 p
 have u11:=f fun p=>o245 g u0 u5 p
 have u12:=t fun p=>o780 g p u10 a13 u6
 have u13:=t fun p=>o821 g p u10 a13 u6
 have u14:=t fun p=>o844 g u11 p a13 u6
 have u15:=t fun p=>o1011 g u12 u9 p a14
 have u16:=f fun p=>o444 g u3 p u14
 have u17:=f fun p=>o459 g p a1 u14
 have u18:=f fun p=>r49 g p u12 a4 a3 a2 u13 a9 u15 a5 u17 a10 a11 a12 a13
 have u19:=t fun p=>o729 g u9 p a8 u18
 have u20:=t fun p=>o745 g p a4 a8 u18
 have u21:=t fun p=>o797 g a4 a8 u18 p
 have u22:=t fun p=>o282 g u7 p u21
 have u23:=t fun p=>o1437 g u21 a0 p a7
 have u24:=f fun p=>o593 g a6 p u22
 have u25:=f fun p=>o596 g u8 p u22
 have u26:=f fun p=>o563 g a1 p u23
 have u27:=t fun p=>o801 g a4 p a3 u25
 have u28:=t fun p=>o804 g p u16 u26 u24
 have u29:=t fun p=>o1125 g u19 u27 p a2
 have u30:=t fun p=>o957 g u20 u28 p u17
 o295 g a5 u30 u29
private lemma r51 (g:Ctx):F g 2 5 8→F g 10 12 13→F g 3 4 6→F g 6 11 12→F g 4 9 10→F g 0 2 4→T g 2 4 6→F g 5 8 11→T g 4 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1444 g p
 have u1:=f fun p=>o1125 g a6 p a0 a7
 have u2:=f fun p=>o1131 g p a8 a0 a7
 have u3:=f fun p=>o1259 g p a2 u1 a3
 have u4:=f fun p=>o912 g p a5 u2 a4
 o684 g u4 u3 a1 u0
private lemma r52 (g:Ctx):T g 5 7 10→T g 0 1 2→T g 4 6 7→F g 4 6 9→T g 4 9 11→F g 10 11 13→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1442 g p
 have u2:=t fun p=>o1443 g p
 have u3:=f fun p=>o1444 g p
 have u4:=t fun p=>o1445 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>o1451 g p
 have u9:=f fun p=>o284 g p a6 a5
 have u10:=t fun p=>r47 g p a4 a2 a6 a5
 have u11:=f fun p=>o247 g u0 u5 p
 have u12:=t fun p=>o208 g u6 u4 p
 have u13:=t fun p=>o1370 g u6 u4 p u5
 have u14:=f fun p=>o1448 g u6 p
 have u15:=t fun p=>o1394 g u7 u0 u5 p
 have u16:=f fun p=>o292 g a1 p u8
 have u17:=t fun p=>o1380 g u6 u7 p u9
 have u18:=f fun p=>o390 g u10 p a2
 have u19:=f fun p=>o399 g u10 p a4
 have u20:=f fun p=>o552 g u12 p a6
 have u21:=t fun p=>o201 g u1 u13 p
 have u22:=t fun p=>o276 g p u9 u15
 have u23:=f fun p=>o533 g p u15 a6
 have u24:=f fun p=>o574 g p u15 a6
 have u25:=f fun p=>o595 g u15 a6 p
 have u26:=t fun p=>o1426 g u15 a6 p a5
 have u27:=t fun p=>o225 g a0 u17 p
 have u28:=f fun p=>o121 g u19 a3 p
 have u29:=f fun p=>o538 g u21 p u22
 have u30:=f fun p=>o233 g p u17 u24
 have u31:=f fun p=>o193 g p u26 u23
 have u32:=f fun p=>o566 g u27 p a6
 have u33:=f fun p=>o244 g u0 u29 p
 have u34:=t fun p=>r50 g p a0 u24 u20 u18 a1 u22 u25 a3 u30 u10 u32 u28 a5 u31
 have u35:=t fun p=>o844 g u33 p a5 u14
 have u36:=f fun p=>o541 g u6 p u34
 have u37:=f fun p=>o588 g u2 u34 p
 have u38:=f fun p=>o459 g p a0 u35
 have u39:=f fun p=>o173 g a3 u36 p
 have u40:=t fun p=>o728 g u16 p a3 u36
 have u41:=t fun p=>o744 g p u18 a3 u36
 have u42:=t fun p=>o795 g u18 a3 u36 p
 have u43:=f fun p=>o172 g u39 u36 p
 have u44:=f fun p=>o321 g p u40 a2
 have u45:=f fun p=>o589 g u2 u42 p
 have u46:=t fun p=>r51 g p u37 u18 u20 u43 u44 u40 u24 a4
 have u47:=t fun p=>o800 g u18 u39 p u45
 have u48:=f fun p=>o295 g a1 p u46
 have u49:=t fun p=>o1413 g u47 u11 p u14
 have u50:=f fun p=>o957 g u41 p u48 u38
 have u51:=f fun p=>o962 g p a2 u48 u38
 have u52:=f fun p=>o448 g u8 p u49
 have u53:=f fun p=>o995 g p u51 a3 u36
 have u54:=f fun p=>o1260 g p u50 u52 u32
 o761 g u53 u54 u37 u3
private lemma r53 (g:Ctx):F g 2 5 7→F g 7 11 12→F g 1 2 5→F g 3 4 6→F g 4 6 9→F g 10 11 13→F g 5 7 10→T g 4 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>o123 g a3 a4 p
 have u8:=f fun p=>o994 g p a2 a0 a6
 have u9:=f fun p=>o1012 g p a2 a0 a6
 have u10:=f fun p=>o962 g p a7 a2 a0
 have u11:=f fun p=>o247 g u0 u3 p
 have u12:=f fun p=>o1448 g u4 p
 have u13:=f fun p=>o546 g u4 u5 p
 have u14:=f fun p=>o121 g u7 a4 p
 have u15:=f fun p=>o64 g u10 a4 p
 have u16:=t fun p=>o760 g u8 p a5 u12
 have u17:=t fun p=>o780 g u9 p a5 u12
 have u18:=f fun p=>o63 g u15 a4 p
 have u19:=t fun p=>o1224 g u16 p u0 u3
 have u20:=f fun p=>o540 g u4 p u17
 have u21:=f fun p=>o959 g p u19 a2 a0
 have u22:=f fun p=>o141 g u14 u20 p
 have u23:=t fun p=>o744 g p a3 a4 u20
 have u24:=t fun p=>o764 g u10 a4 u20 p
 have u25:=f fun p=>o59 g u21 u18 p
 have u26:=f fun p=>o957 g u23 p a2 a0
 have u27:=f fun p=>o589 g u1 u24 p
 have u28:=t fun p=>o759 g u25 p u13 u2
 have u29:=t fun p=>o754 g u21 u22 p u27
 have u30:=t fun p=>o1254 g u28 u26 p a1
 have u31:=t fun p=>o1413 g u29 u11 p u12
 o448 g u6 u30 u31
private lemma r54 (g:Ctx):F g 6 9 10→F g 6 10 14→F g 3 4 6→F g 4 6 9→False:=
 fun a0 a1 a2 a3=>
 have u0:=t fun p=>o1443 g p
 have u1:=f fun p=>o173 g a3 a0 p
 have u2:=t fun p=>o795 g a2 a3 a0 p
 have u3:=t fun p=>o800 g a2 u1 a1 p
 o589 g u0 u2 u3
private lemma r55 (g:Ctx):F g 7 11 13→F g 1 2 7→F g 10 11 13→F g 3 6 9→F g 3 4 6→F g 5 7 10→F g 12 13 15→F g 4 6 9→F g 1 2 5→F g 1 2 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=f fun p=>o247 g u0 u2 p
 have u6:=f fun p=>o453 g p u3 u1
 have u7:=f fun p=>o543 g u3 u1 p
 have u8:=t fun p=>o1370 g u3 u1 p u2
 have u9:=f fun p=>o1448 g u3 p
 have u10:=f fun p=>o547 g u3 u4 p
 have u11:=t fun p=>o1375 g u3 u4 a5 p
 have u12:=t fun p=>o1394 g u4 u0 u2 p
 have u13:=f fun p=>o1405 g p u5 a0 u9
 have u14:=f fun p=>o1413 g p u5 a0 u9
 have u15:=f fun p=>o1423 g u11 p a0 u9
 have u16:=t fun p=>o729 g a9 p a7 u13
 have u17:=t fun p=>o745 g p a4 a7 u13
 have u18:=t fun p=>o797 g a4 a7 u13 p
 have u19:=t fun p=>o735 g a8 u6 p u14
 have u20:=t fun p=>r54 g p u14 a4 a7
 have u21:=t fun p=>o91 g p u6 u16
 have u22:=t fun p=>o282 g u10 p u18
 have u23:=t fun p=>o1438 g u18 u7 p a6
 have u24:=f fun p=>o540 g u3 u20 p
 have u25:=f fun p=>o541 g u3 u20 p
 have u26:=f fun p=>o424 g u21 p u8
 have u27:=f fun p=>o596 g u12 p u22
 have u28:=f fun p=>o284 g p u23 a2
 have u29:=t fun p=>o821 g p u24 a2 u9
 have u30:=t fun p=>o1437 g u18 u25 p a6
 have u31:=t fun p=>o1182 g u29 p u26 a5
 have u32:=f fun p=>o475 g p u11 u30
 have u33:=f fun p=>o551 g u19 p u30
 have u34:=f fun p=>o300 g p u17 u31
 have u35:=t fun p=>o799 g a4 p u33 u15
 have u36:=t fun p=>o622 g u34 p a3 u13
 have u37:=f fun p=>o434 g u16 u35 p
 have u38:=f fun p=>o984 g u36 p a1 u32
 o815 g u38 u37 u28 u27
private lemma r56 (g:Ctx):T g 2 4 6→T g 1 3 4→F g 3 6 9→F g 2 7 10→F g 1 2 7→F g 5 7 10→T g 3 9 10→F g 10 11 13→T g 4 6 10→False:=
 fun a0 a1 a2 a3 a4 a5 _a6 a7 a8=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=f fun p=>o434 g a0 a8 p
 have u4:=f fun p=>o453 g p u2 u0
 have u5:=t fun p=>o1370 g u2 u0 p u1
 have u6:=f fun p=>o1448 g u2 p
 have u7:=t fun p=>o91 g p u4 a0
 have u8:=t fun p=>o816 g p u3 a7 u6
 have u9:=f fun p=>o1410 g p u3 a7 u6
 have u10:=f fun p=>o424 g u7 p u5
 have u11:=f fun p=>o984 g p u8 a4 a3
 have u12:=t fun p=>o1179 g u8 p u10 a5
 have u13:=t fun p=>o622 g p u11 a2 u9
 o300 g u13 a1 u12
private lemma r57 (g:Ctx):T g 1 3 4→F g 6 10 12→F g 1 2 4→F g 4 7 11→F g 4 6 9→F g 5 7 11→T g 4 6 10→F g 10 11 13→F g 3 6 9→F g 2 7 10→F g 1 2 7→F g 5 7 10→T g 3 9 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=f fun p=>r56 g p a0 a8 a9 a10 a11 a12 a7 a6
 have u7:=f fun p=>o157 g p u3 a4
 have u8:=f fun p=>o521 g p u3 u1
 have u9:=t fun p=>o1370 g u3 u1 p u2
 have u10:=f fun p=>o1448 g u3 p
 have u11:=f fun p=>o546 g u3 u4 p
 have u12:=t fun p=>o729 g a2 u6 a4 p
 have u13:=t fun p=>o1410 g u12 p a7 u10
 have u14:=t fun p=>o1309 g a6 u13 p a5
 have u15:=t fun p=>o1311 g a6 u13 p u2
 have u16:=f fun p=>o424 g p u14 u9
 have u17:=f fun p=>o322 g p u5 u15
 have u18:=f fun p=>o363 g a0 p u15
 have u19:=f fun p=>o954 g p a2 u16 u8
 have u20:=f fun p=>o890 g p u17 u16 u7
 have u21:=f fun p=>o1208 g p u13 u18 a3
 have u22:=t fun p=>o646 g u20 p u11 u0
 o1077 g u22 u19 u21 a1
private lemma r58 (g:Ctx):F g 1 3 4→T g 4 6 10→F g 10 11 13→T g 2 3 4→F g 3 4 6→F g 4 6 9→T g 1 9 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1451 g p
 have u4:=t fun p=>o745 g a0 a4 a5 p
 have u5:=f fun p=>o247 g u0 u1 p
 have u6:=f fun p=>o1448 g u2 p
 have u7:=t fun p=>o1405 g u4 u5 p u6
 have u8:=t fun p=>o1410 g u4 p a2 u6
 have u9:=t fun p=>o271 g p a2 u7
 have u10:=t fun p=>o1311 g a1 u8 p u1
 have u11:=f fun p=>o446 g u3 p u9
 have u12:=f fun p=>o393 g a3 p u10
 o1015 g a6 a0 u12 u11
private lemma r59 (g:Ctx):T g 4 6 10→F g 5 7 12→T g 1 9 10→T g 0 9 10→F g 4 7 11→T g 5 10 11→F g 1 2 4→F g 1 2 7→F g 2 7 11→F g 7 8 12→F g 6 11 12→F g 4 6 9→F g 5 7 11→F g 10 11 13→F g 3 6 9→F g 5 7 10→T g 3 9 10→T g 2 3 4→F g 3 4 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1451 g p
 have u4:=t fun p=>o226 g a12 p a5
 have u5:=t fun p=>r58 g p a0 a13 a17 a18 a11 a2
 have u6:=f fun p=>o521 g p u2 u0
 have u7:=t fun p=>o1370 g u2 u0 p u1
 have u8:=f fun p=>o112 g p u4 a8
 have u9:=t fun p=>r57 g u5 p a6 a4 a11 a12 a0 a13 a14 u8 a7 a15 a16
 have u10:=t fun p=>o263 g p a10 u9
 have u11:=t fun p=>o1325 g a0 u9 p a1
 have u12:=t fun p=>o1326 g a0 u9 p a9
 have u13:=f fun p=>o424 g p u11 u7
 have u14:=f fun p=>o322 g p u3 u12
 have u15:=f fun p=>o363 g u5 p u12
 have u16:=f fun p=>o954 g p a6 u13 u6
 have u17:=f fun p=>o21 g p a17 u14
 have u18:=f fun p=>o1197 g p a5 u15 a4
 have u19:=f fun p=>o1208 g p u10 u15 a4
 have u20:=t fun p=>o924 g a3 u17 p u18
 have u21:=t fun p=>o921 g a3 p u16 u19
 have u22:=f fun p=>o400 g u20 p u7
 have u23:=f fun p=>o855 g u21 p u14 u13
 o1016 g a2 u23 u22 a15
private lemma r60 (g:Ctx):T g 6 9 10→F g 1 2 7→F g 5 7 10→F g 1 2 4→F g 3 4 6→F g 4 6 9→F g 10 11 13→F g 3 6 9→T g 2 3 4→T g 11 12 13→F g 1 2 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>o284 g p a9 a6
 have u8:=f fun p=>o1388 g a0 p u0 u3
 have u9:=t fun p=>o207 g u4 a0 p
 have u10:=t fun p=>o208 g u4 u2 p
 have u11:=f fun p=>o520 g p u4 a0
 have u12:=f fun p=>o541 g u4 a0 p
 have u13:=t fun p=>o1370 g u4 u2 p u3
 have u14:=t fun p=>o1371 g u4 u2 a2 p
 have u15:=f fun p=>o1448 g u4 p
 have u16:=f fun p=>o546 g u4 u5 p
 have u17:=t fun p=>o1394 g u5 u0 u3 p
 have u18:=t fun p=>o1380 g u4 u5 p u7
 have u19:=f fun p=>o552 g u10 p a9
 have u20:=t fun p=>o693 g p u8 a6 u15
 have u21:=t fun p=>o780 g p u8 a6 u15
 have u22:=t fun p=>o821 g p u8 a6 u15
 have u23:=f fun p=>o595 g u17 a9 p
 have u24:=t fun p=>o1012 g u21 a10 p a2
 have u25:=t fun p=>r55 g p a1 a6 a7 a4 a2 u23 a5 a10 a3
 have u26:=f fun p=>o455 g u24 u13 p
 have u27:=t fun p=>o274 g u25 a9 p
 have u28:=f fun p=>o448 g u6 p u25
 have u29:=f fun p=>o463 g u24 p u25
 have u30:=f fun p=>o464 g u24 p u27
 have u31:=t fun p=>o1376 g u4 u5 u29 p
 have u32:=f fun p=>o476 g p u31 a9
 have u33:=f fun p=>o112 g p u14 u32
 have u34:=f fun p=>r59 g p u30 u21 u20 u28 u18 a3 a1 u32 u26 u19 a5 u29 a6 a7 a2 u22 a8 a4
 have u35:=f fun p=>o987 g p u22 a1 u33
 have u36:=f fun p=>o127 g a4 u34 p
 have u37:=f fun p=>o158 g u11 u34 p
 have u38:=t fun p=>o1010 g u21 a3 p u34
 have u39:=t fun p=>o1014 g u21 p a4 u34
 have u40:=t fun p=>o759 g u35 p u16 u1
 have u41:=f fun p=>o126 g u36 u34 p
 have u42:=t fun p=>o1009 g u21 a3 p u37
 have u43:=t fun p=>o1252 g u40 a4 u34 p
 have u44:=t fun p=>o1253 g u40 a4 p u19
 have u45:=f fun p=>o424 g u42 p u13
 have u46:=f fun p=>o551 g u9 u43 p
 have u47:=f fun p=>o438 g u38 u44 p
 have u48:=t fun p=>o1182 g u22 p u45 a2
 have u49:=f fun p=>o1437 g p u12 u46 u23
 have u50:=f fun p=>o300 g p u39 u48
 have u51:=t fun p=>o627 g u50 u35 p u49
 have u52:=t fun p=>o921 g u20 u50 p u41
 have u53:=t fun p=>o1285 g u51 p u47 u15
 o1021 g u52 u53 a1 u32
private lemma r61 (g:Ctx):T g 1 4 6→F g 1 4 9→F g 3 4 6→F g 6 11 12→F g 10 12 13→F g 4 9 10→F g 2 7 11→F g 1 2 7→T g 4 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1444 g p
 have u1:=f fun p=>o1028 g a0 p a7 a6
 have u2:=f fun p=>o308 g p a0 a8
 have u3:=f fun p=>o1259 g p a2 u1 a3
 have u4:=f fun p=>o911 g p u2 a1 a5
 o684 g u4 u3 a4 u0
private lemma r62 (g:Ctx):F g 5 7 11→F g 1 2 7→F g 6 9 10→T g 2 4 6→F g 10 11 13→F g 4 6 9→T g 4 6 7→T g 4 9 11→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=t fun p=>o1443 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=f fun p=>o173 g a5 a2 p
 have u7:=t fun p=>r35 g a2 p a8 a4 a7 a6
 have u8:=t fun p=>o208 g u4 u2 p
 have u9:=f fun p=>o453 g p u4 u2
 have u10:=t fun p=>o1370 g u4 u2 p u3
 have u11:=f fun p=>o1448 g u4 p
 have u12:=t fun p=>o259 g a2 p u5
 have u13:=t fun p=>o1376 g u4 u5 a0 p
 have u14:=f fun p=>o172 g u6 a2 p
 have u15:=t fun p=>o69 g u7 a3 p
 have u16:=f fun p=>o390 g u7 p a6
 have u17:=f fun p=>o552 g u8 p a8
 have u18:=t fun p=>o91 g p u9 a3
 have u19:=f fun p=>o588 g u0 u12 p
 have u20:=f fun p=>o476 g p u13 a8
 have u21:=f fun p=>o409 g u15 p u2
 have u22:=t fun p=>o744 g p u16 a5 a2
 have u23:=t fun p=>o795 g u16 a5 a2 p
 have u24:=f fun p=>o424 g u18 p u10
 have u25:=f fun p=>o1030 g p a7 a1 u20
 have u26:=f fun p=>o589 g u0 u23 p
 have u27:=f fun p=>r61 g p u25 u16 u17 u19 u14 u20 a1 a6
 have u28:=f fun p=>o995 g p u27 a5 a2
 have u29:=t fun p=>o760 g u28 p a4 u11
 have u30:=t fun p=>o761 g u28 p u19 u1
 have u31:=t fun p=>o1223 g u29 p u24 a0
 have u32:=t fun p=>o1259 g u30 u16 p u17
 have u33:=f fun p=>o300 g p u22 u31
 have u34:=f fun p=>o438 g a3 u32 p
 have u35:=t fun p=>o621 g u33 p u21 a2
 have u36:=t fun p=>o628 g u33 u28 p u26
 have u37:=f fun p=>o1021 g u35 p a1 u20
 o1289 g u36 u37 u34 u11
private lemma r63 (g:Ctx):T g 2 5 8→T g 0 1 2→F g 10 11 13→T g 4 6 7→T g 11 12 13→T g 4 9 11→F g 4 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=f fun p=>o295 g a1 p a0
 have u7:=t fun p=>r47 g p a5 a3 a4 a2
 have u8:=f fun p=>r52 g p a1 a3 a6 a5 a2 a4
 have u9:=t fun p=>o1370 g u3 u1 p u2
 have u10:=t fun p=>o1394 g u4 u0 u2 p
 have u11:=f fun p=>o292 g a1 p u5
 have u12:=f fun p=>o390 g u7 p a3
 have u13:=f fun p=>o399 g u7 p a5
 have u14:=t fun p=>o109 g a0 u9 p
 have u15:=f fun p=>o595 g u10 a4 p
 have u16:=f fun p=>o121 g u13 a6 p
 have u17:=f fun p=>o298 g a1 p u14
 have u18:=t fun p=>r55 g p u17 a2 u16 u12 u8 u15 a6 u6 u11
 have u19:=f fun p=>r60 g p u17 u8 u11 u12 a6 a2 u16 u7 a4 u6
 have u20:=t fun p=>o728 g u11 p a6 u19
 have u21:=t fun p=>r62 g p u17 u19 u20 a2 a6 a3 a5 a4
 have u22:=f fun p=>o463 g p u21 u18
 have u23:=f fun p=>o566 g u21 p a4
 r53 g u22 u23 u6 u12 a6 a2 u8 a3
private lemma r64 (g:Ctx):F g 6 9 10→F g 2 5 8→F g 6 11 12→F g 3 4 6→F g 5 8 11→T g 4 9 11→T g 4 6 7→F g 4 6 9→F g 1 2 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=t fun p=>o1443 g p
 have u1:=f fun p=>o173 g a7 a0 p
 have u2:=t fun p=>o794 g a3 a7 a0 p
 have u3:=t fun p=>o728 g a8 p a7 a0
 have u4:=f fun p=>o172 g u1 a0 p
 have u5:=f fun p=>o588 g u0 u2 p
 have u6:=f fun p=>o321 g p u3 a6
 r51 g a1 u5 a3 a2 u4 u6 u3 a4 a5
private lemma r65 (g:Ctx):T g 0 1 2→F g 4 6 9→F g 10 11 13→T g 4 9 11→T g 4 6 7→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=t fun p=>r47 g p a3 a4 a5 a2
 have u8:=f fun p=>r52 g p a0 a4 a1 a3 a2 a5
 have u9:=f fun p=>r63 g p a0 a2 a4 a5 a3 a1
 have u10:=t fun p=>o208 g u4 u2 p
 have u11:=t fun p=>o1370 g u4 u2 p u3
 have u12:=f fun p=>o1448 g u4 p
 have u13:=f fun p=>o546 g u4 u5 p
 have u14:=t fun p=>o1394 g u5 u0 u3 p
 have u15:=f fun p=>o292 g a0 p u6
 have u16:=f fun p=>o390 g u7 p a4
 have u17:=f fun p=>o552 g u10 p a5
 have u18:=f fun p=>o110 g p u11 u9
 have u19:=f fun p=>o533 g p u14 a5
 have u20:=f fun p=>o574 g p u14 a5
 have u21:=t fun p=>o1426 g u14 a5 p a2
 have u22:=f fun p=>o1091 g u7 p u18 u8
 have u23:=t fun p=>r64 g p u9 u17 u16 u20 a3 a4 a1 u15
 have u24:=f fun p=>o193 g p u21 u19
 have u25:=t fun p=>o809 g u22 p a2 u12
 have u26:=f fun p=>o540 g u4 u23 p
 have u27:=f fun p=>o1133 g p u25 u9 u20
 have u28:=t fun p=>o780 g p u26 a2 u12
 have u29:=t fun p=>o821 g p u26 a2 u12
 have u30:=t fun p=>o1011 g u28 u15 p u24
 have u31:=f fun p=>o986 g p u29 u15 u27
 have u32:=f fun p=>o95 g u30 p u9
 have u33:=t fun p=>o759 g u31 p u13 u1
 have u34:=t fun p=>o1253 g u33 u16 p u17
 have u35:=f fun p=>o1125 g p u34 u9 u20
 have u36:=t fun p=>o729 g u15 u35 a1 p
 have u37:=t fun p=>o1010 g u28 u15 u35 p
 have u38:=t fun p=>o1410 g u36 p a2 u12
 o1310 g u37 u38 u32 u20
private lemma r66 (g:Ctx):F g 6 10 11→F g 2 5 7→F g 0 1 2→F g 9 10 12→T g 2 3 6→F g 12 13 15→F g 4 6 9→F g 2 4 6→F g 3 4 6→F g 10 11 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1446 g p
 have u1:=t fun p=>o1449 g p
 have u2:=t fun p=>o1450 g p
 have u3:=t fun p=>o1451 g p
 have u4:=t fun p=>o614 g a2 p a7 a6
 have u5:=f fun p=>o1448 g u1 p
 have u6:=f fun p=>o546 g u1 u2 p
 have u7:=t fun p=>o49 g u4 u3 p
 have u8:=f fun p=>o352 g u4 u3 p
 have u9:=t fun p=>o816 g p a0 a9 u5
 have u10:=f fun p=>o1410 g p a0 a9 u5
 have u11:=t fun p=>o834 g u8 p a9 u5
 have u12:=t fun p=>o1095 g a4 u9 a1 p
 have u13:=t fun p=>o786 g a7 a6 u10 p
 have u14:=f fun p=>o1164 g p a7 a6 u10
 have u15:=f fun p=>o1278 g p a8 a6 u10
 have u16:=f fun p=>o357 g u7 p u11
 have u17:=t fun p=>o1437 g u13 a3 p a5
 have u18:=t fun p=>o611 g a2 u0 u14 p
 have u19:=t fun p=>o607 g a2 u0 p u15
 have u20:=f fun p=>o563 g u12 p u17
 have u21:=t fun p=>o1298 g u18 p u6 a5
 o1139 g u19 u21 u16 u20
private lemma r67 (g:Ctx):F g 2 4 6→T g 2 3 10→T g 11 12 13→T g 5 6 10→F g 10 11 13→F g 3 4 6→F g 4 6 9→F g 0 1 2→T g 3 9 10→F g 9 10 12→T g 2 3 6→T g 1 9 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>o284 g p a2 a4
 have u9:=t fun p=>o1111 g a1 a0 a6 p
 have u10:=t fun p=>o614 g a7 p a0 a6
 have u11:=f fun p=>o247 g u0 u4 p
 have u12:=t fun p=>o1370 g u5 u2 p u4
 have u13:=f fun p=>o1448 g u5 p
 have u14:=t fun p=>o1394 g u6 u0 u4 p
 have u15:=t fun p=>o1380 g u5 u6 p u8
 have u16:=f fun p=>o540 g u5 u9 p
 have u17:=f fun p=>o351 g u10 u7 p
 have u18:=t fun p=>o276 g p u8 u14
 have u19:=f fun p=>o574 g p u14 a2
 have u20:=f fun p=>o595 g u14 a2 p
 have u21:=t fun p=>o693 g p u16 a4 u13
 have u22:=f fun p=>o161 g p u12 u17
 have u23:=f fun p=>o556 g u12 p u18
 have u24:=f fun p=>o233 g p u15 u19
 have u25:=t fun p=>o928 g u21 p u17 u23
 have u26:=t fun p=>o1018 g a11 p u22 u24
 have u27:=t fun p=>o45 g u10 u26 p
 have u28:=f fun p=>o353 g u27 p u12
 have u29:=t fun p=>r66 g p u28 a7 a9 a10 u20 a6 a0 a5 a4
 have u30:=f fun p=>o1310 g p u29 u22 u19
 have u31:=t fun p=>o926 g u21 p a0 u30
 have u32:=f fun p=>o1099 g p a8 a0 u30
 have u33:=t fun p=>o25 g u31 u25 p
 have u34:=t fun p=>o606 g a7 u3 u32 p
 have u35:=t fun p=>o607 g a7 u3 u32 p
 have u36:=t fun p=>o1252 g u34 a5 u30 p
 have u37:=t fun p=>o1278 g u35 a5 a6 p
 have u38:=t fun p=>o1286 g u35 p a4 u13
 have u39:=f fun p=>o551 g a3 u36 p
 have u40:=t fun p=>o1405 g u37 u11 p u13
 have u41:=t fun p=>o1123 g a1 u38 u28 p
 have u42:=t fun p=>o1287 g u35 p u39 u1
 have u43:=f fun p=>o330 g u33 p u40
 have u44:=f fun p=>o566 g u41 p a2
 o1141 g a1 u42 u43 u44
private lemma r68 (g:Ctx):F g 5 7 11→T g 0 3 4→F g 0 1 2→T g 3 9 10→F g 4 5 7→T g 2 4 10→T g 4 10 11→T g 5 10 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1447 g p
 have u1:=t fun p=>o1132 g a5 a6 p a0
 have u2:=f fun p=>o225 g p a7 a0
 have u3:=t fun p=>o1315 g a6 a4 p u0
 have u4:=t fun p=>o1182 g a3 p a4 u2
 have u5:=f fun p=>o353 g p u1 u3
 o857 g a1 u4 a2 u5
private lemma r69 (g:Ctx):F g 10 12 13→T g 3 9 10→F g 0 1 2→T g 4 6 7→T g 11 12 13→F g 10 11 13→F g 3 4 6→T g 0 9 10→T g 2 4 6→T g 2 3 6→F g 4 6 9→F g 9 10 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>o284 g p a4 a5
 have u8:=f fun p=>o321 g p a8 a3
 have u9:=f fun p=>o350 g p a8 a3
 have u10:=f fun p=>o428 g a8 a3 p
 have u11:=f fun p=>o429 g a8 a3 p
 have u12:=f fun p=>o409 g a9 p u2
 have u13:=f fun p=>o157 g p u4 a10
 have u14:=t fun p=>o1370 g u4 u2 p u3
 have u15:=f fun p=>o1448 g u4 p
 have u16:=f fun p=>o546 g u4 u5 p
 have u17:=t fun p=>o1394 g u5 u0 u3 p
 have u18:=t fun p=>o1380 g u4 u5 p u7
 have u19:=f fun p=>o2 g a2 u8 p
 have u20:=t fun p=>o920 g a7 a2 u9 p
 have u21:=t fun p=>o845 g u10 p a0 u1
 have u22:=t fun p=>o1396 g u5 u10 p u7
 have u23:=t fun p=>o613 g a2 u9 p u13
 have u24:=f fun p=>o595 g u17 a4 p
 have u25:=f fun p=>o445 g u6 p u21
 have u26:=f fun p=>o264 g p u22 u3
 have u27:=f fun p=>o424 g u23 p u14
 have u28:=f fun p=>o1437 g p a11 a0 u24
 have u29:=t fun p=>o923 g a7 u19 p u25
 have u30:=t fun p=>o1186 g a1 p u0 u26
 have u31:=t fun p=>o797 g a6 a10 p u28
 have u32:=t fun p=>o1405 g u31 u11 p u15
 have u33:=t fun p=>o1410 g u31 p a5 u15
 have u34:=f fun p=>o380 g u29 p u32
 have u35:=f fun p=>o410 g a9 p u33
 have u36:=f fun p=>o434 g a8 p u33
 have u37:=f fun p=>o125 g a6 u35 p
 have u38:=t fun p=>o927 g a7 p a6 u36
 have u39:=t fun p=>o809 g u37 p a5 u15
 have u40:=t fun p=>o810 g u37 p a0 u1
 have u41:=t fun p=>r68 g p u38 a2 a1 u27 u20 u39 u18
 have u42:=f fun p=>o566 g u41 p a4
 have u43:=t fun p=>o1151 g u20 u40 p u42
 have u44:=f fun p=>o360 g p u43 u32
 have u45:=f fun p=>o875 g u38 p a2 u44
 have u46:=f fun p=>o877 g p u30 a2 u44
 have u47:=f fun p=>o1254 g p u45 u34 u42
 have u48:=f fun p=>o31 g u46 u12 p
 o683 g u48 u47 u16 u1
private lemma r70 (g:Ctx):F g 3 9 12→T g 10 12 13→T g 4 9 12→T g 3 9 10→T g 7 10 11→F g 0 1 2→T g 3 6 7→F g 1 2 4→F g 3 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o606 g a5 u2 p a0
 have u7:=f fun p=>o453 g p u4 u1
 have u8:=t fun p=>o1370 g u4 u1 p u3
 have u9:=f fun p=>o546 g u4 u5 p
 have u10:=t fun p=>o683 g p a0 u9 u0
 have u11:=t fun p=>o31 g p a8 u10
 have u12:=t fun p=>o895 g u10 a5 a7 p
 have u13:=t fun p=>o864 g u11 a5 p u7
 have u14:=t fun p=>o877 g u11 a6 a5 p
 have u15:=f fun p=>o353 g u13 p u8
 have u16:=f fun p=>o357 g u14 p a4
 have u17:=t fun p=>o1100 g u6 a3 u15 p
 have u18:=t fun p=>o1149 g u12 a2 u16 p
 o563 g u17 u18 a1
private lemma r71 (g:Ctx):F g 7 10 12→T g 0 3 4→F g 0 1 2→T g 7 10 11→T g 3 9 12→T g 2 3 9→F g 10 12 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1451 g p
 have u1:=t fun p=>o1139 g a5 a4 p a0
 have u2:=f fun p=>o444 g u0 p a3
 have u3:=f fun p=>o357 g p u1 a3
 have u4:=t fun p=>o804 g p u2 a0 a6
 o875 g a1 u4 a2 u3
private lemma r72 (g:Ctx):T g 6 9 10→F g 0 1 2→F g 3 4 6→F g 4 6 9→F g 10 11 13→T g 4 9 12→F g 3 6 9→T g 4 6 7→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1442 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=f fun p=>o284 g p a8 a4
 have u8:=t fun p=>o603 g a1 u3 p a6
 have u9:=f fun p=>o1388 g a0 p u0 u4
 have u10:=t fun p=>o207 g u5 a0 p
 have u11:=f fun p=>o452 g p u5 a0
 have u12:=f fun p=>o541 g u5 a0 p
 have u13:=t fun p=>o1370 g u5 u2 p u4
 have u14:=f fun p=>o1448 g u5 p
 have u15:=f fun p=>o547 g u5 u6 p
 have u16:=t fun p=>o1394 g u6 u0 u4 p
 have u17:=t fun p=>o201 g u1 u13 p
 have u18:=t fun p=>o693 g p u9 a4 u14
 have u19:=t fun p=>o780 g p u9 a4 u14
 have u20:=t fun p=>o821 g p u9 a4 u14
 have u21:=t fun p=>o276 g p u7 u16
 have u22:=t fun p=>o919 g u18 a1 u3 p
 have u23:=f fun p=>o538 g u17 p u21
 have u24:=f fun p=>o556 g u13 p u21
 have u25:=t fun p=>r67 g p u22 a8 u10 a4 a2 a3 a1 u20 u12 u8 u19
 have u26:=f fun p=>o244 g u0 u23 p
 have u27:=t fun p=>o1186 g u20 p u0 u24
 have u28:=t fun p=>o91 g p u11 u25
 have u29:=f fun p=>o350 g p u25 a7
 have u30:=t fun p=>r69 g p u20 a1 a7 a8 a4 a2 u18 u25 u8 a3 u12
 have u31:=t fun p=>o844 g u26 p a4 u14
 have u32:=f fun p=>o424 g u28 p u13
 have u33:=f fun p=>o551 g u10 p u30
 have u34:=t fun p=>r70 g p u30 a5 u20 u31 a1 u27 u29 a6
 have u35:=t fun p=>o1252 g u34 a2 p u33
 have u36:=f fun p=>o434 g u25 u35 p
 have u37:=t fun p=>o816 g p u36 a4 u14
 have u38:=f fun p=>o1410 g p u36 a4 u14
 have u39:=t fun p=>o669 g p a2 a3 u38
 have u40:=t fun p=>o797 g a2 a3 u38 p
 have u41:=f fun p=>o1278 g p a2 a3 u38
 have u42:=t fun p=>o282 g u15 p u40
 have u43:=t fun p=>o607 g a1 u3 p u41
 have u44:=f fun p=>o593 g u21 p u42
 have u45:=t fun p=>r71 g p u39 a1 u31 u34 u43 u44
 have u46:=f fun p=>o563 g p u45 u30
 have u47:=t fun p=>o1095 g u8 u37 p u46
 have u48:=t fun p=>o1179 g u37 p u32 u46
 have u49:=f fun p=>o353 g p u47 u13
 o857 g u39 u48 a1 u49
private lemma r73 (g:Ctx):T g 2 5 7→T g 3 9 11→F g 4 6 9→F g 0 1 2→F g 6 9 10→T g 0 3 4→T g 7 11 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=f fun p=>o463 g a0 p a6
 have u4:=f fun p=>o157 g p u2 a2
 have u5:=f fun p=>o381 g p u2 u0
 have u6:=t fun p=>o1370 g u2 u0 p u1
 have u7:=f fun p=>o353 g p a0 u6
 have u8:=f fun p=>o50 g u7 u5 p
 have u9:=f fun p=>o857 g a5 p a3 u7
 have u10:=t fun p=>o617 g a3 u8 p a4
 have u11:=t fun p=>o1215 g a1 u9 p u3
 have u12:=t fun p=>o99 g p a2 u10
 have u13:=f fun p=>o424 g p u11 u6
 o96 g u13 u4 u12
private lemma r74 (g:Ctx):T g 3 9 12→F g 0 1 2→T g 0 3 4→T g 7 11 13→T g 2 3 9→T g 11 12 13→F g 4 6 9→F g 6 9 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=t fun p=>o1445 g p
 have u1:=t fun p=>o1451 g p
 have u2:=f fun p=>o579 g u0 p a5
 have u3:=f fun p=>o448 g u1 p a3
 have u4:=t fun p=>o154 g p u2 a0
 have u5:=f fun p=>r73 g p u4 a6 a1 a7 a2 a3
 have u6:=t fun p=>o1118 g a4 u4 u5 p
 have u7:=f fun p=>o566 g u6 p a5
 have u8:=t fun p=>o1140 g a4 a0 p u7
 have u9:=t fun p=>o1254 g a0 p u3 u7
 have u10:=f fun p=>o360 g p u8 a3
 o875 g a2 u9 a1 u10
private lemma r75 (g:Ctx):F g 4 6 9→T g 4 9 11→T g 4 6 7→T g 11 12 13→F g 10 11 13→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>o1451 g p
 have u9:=t fun p=>r47 g p a1 a2 a3 a4
 have u10:=f fun p=>r65 g p a0 a4 a1 a2 a3
 have u11:=f fun p=>o247 g u0 u5 p
 have u12:=f fun p=>o453 g p u6 u3
 have u13:=t fun p=>o1370 g u6 u3 p u5
 have u14:=f fun p=>o1448 g u6 p
 have u15:=f fun p=>o546 g u6 u7 p
 have u16:=f fun p=>o390 g u9 p a2
 have u17:=f fun p=>o399 g u9 p a1
 have u18:=f fun p=>o121 g u17 a0 p
 have u19:=t fun p=>o808 g u17 p u15 u2
 have u20:=f fun p=>r72 g p u10 u16 a0 a4 u19 u18 a2 a3
 have u21:=f fun p=>o173 g a0 u20 p
 have u22:=t fun p=>o259 g u20 p u7
 have u23:=t fun p=>o668 g p u16 a0 u20
 have u24:=f fun p=>o1184 g p u16 a0 u20
 have u25:=t fun p=>r54 g u20 p u16 a0
 have u26:=f fun p=>o172 g u21 u20 p
 have u27:=f fun p=>o588 g u1 u22 p
 have u28:=t fun p=>o605 g u10 u4 p u24
 have u29:=t fun p=>o1413 g u25 u11 p u14
 have u30:=f fun p=>o448 g u8 p u29
 have u31:=f fun p=>r74 g p u10 u23 u29 u28 a3 a0 u20
 have u32:=t fun p=>o683 g p u31 u15 u2
 have u33:=f fun p=>o1290 g p u31 u15 u2
 have u34:=t fun p=>o31 g p u18 u32
 have u35:=t fun p=>o609 g u10 u4 p u33
 have u36:=t fun p=>o864 g u34 u10 p u12
 have u37:=t fun p=>o1111 g u35 p a0 u20
 have u38:=f fun p=>o353 g u36 p u13
 have u39:=f fun p=>o350 g p u37 a2
 have u40:=t fun p=>o616 g u10 u39 p u26
 have u41:=t fun p=>o1130 g u40 a1 u38 p
 have u42:=f fun p=>o566 g u41 p a3
 have u43:=t fun p=>o1150 g u40 u19 p u42
 have u44:=f fun p=>o360 g p u43 u29
 have u45:=f fun p=>o875 g u23 p u10 u44
 have u46:=f fun p=>o878 g p a2 u10 u44
 have u47:=f fun p=>o1260 g p u45 u30 u42
 have u48:=f fun p=>o913 g p u46 a0 u20
 o684 g u48 u47 u27 u2
private lemma r76 (g:Ctx):F g 3 9 12→F g 3 4 5→T g 4 6 9→T g 7 10 11→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>o243 g u0 u1 p
 have u9:=f fun p=>o433 g p a2 u3
 have u10:=f fun p=>o527 g a2 u3 p
 have u11:=f fun p=>o247 g u0 u4 p
 have u12:=t fun p=>o1307 g a2 u3 p u4
 have u13:=f fun p=>o521 g p u5 u3
 have u14:=t fun p=>o1370 g u5 u3 p u4
 have u15:=f fun p=>o1448 g u5 p
 have u16:=f fun p=>o143 g p u6 a0
 have u17:=f fun p=>o529 g a2 u6 p
 have u18:=t fun p=>o1394 g u6 u0 u4 p
 have u19:=t fun p=>o1395 g u6 u8 p u10
 have u20:=t fun p=>o105 g u7 u12 p
 have u21:=f fun p=>o322 g p u7 u12
 have u22:=f fun p=>o351 g p u7 u12
 have u23:=f fun p=>o144 g p u6 u16
 have u24:=t fun p=>o683 g p a0 u17 u2
 have u25:=t fun p=>o759 g p a0 u17 u2
 have u26:=f fun p=>o574 g p u18 a4
 have u27:=f fun p=>o595 g u18 a4 p
 have u28:=t fun p=>o31 g p u23 u24
 have u29:=t fun p=>o61 g p u23 u25
 have u30:=t fun p=>o1305 g a2 u3 p u26
 have u31:=t fun p=>o863 g u28 p u22 u9
 have u32:=t fun p=>o865 g u28 u21 p u13
 have u33:=t fun p=>o95 g u20 u30 p
 have u34:=f fun p=>o424 g u32 p u14
 have u35:=f fun p=>o295 g u31 p u33
 have u36:=t fun p=>o1304 g a2 u3 u34 p
 have u37:=t fun p=>o1319 g a2 u6 u34 p
 have u38:=f fun p=>o566 g u36 p a4
 have u39:=t fun p=>o1321 g a2 u6 p u38
 have u40:=f fun p=>o448 g u7 u39 p
 have u41:=t fun p=>o812 g p u11 u40 u15
 have u42:=t fun p=>o959 g u29 u41 u35 p
 have u43:=f fun p=>o457 g u42 p u19
 have u44:=f fun p=>o459 g u42 p a3
 have u45:=f fun p=>o464 g u42 u37 p
 have u46:=t fun p=>o791 g a1 u34 u43 p
 have u47:=t fun p=>o792 g a1 u34 u44 p
 have u48:=f fun p=>o1301 g a2 p u34 u44
 have u49:=f fun p=>o1421 g u46 p u40 u15
 have u50:=f fun p=>o1425 g u47 p u45 u27
 o814 g u23 u48 u49 u50
private lemma r77 (g:Ctx):F g 4 5 7→F g 3 6 9→F g 6 9 10→F g 12 13 15→F g 7 11 13→T g 2 5 7→F g 3 4 5→F g 5 7 10→T g 4 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1445 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o792 g a6 a0 a7 p
 have u6:=f fun p=>o243 g u0 u1 p
 have u7:=f fun p=>o527 g a8 u2 p
 have u8:=f fun p=>o1448 g u3 p
 have u9:=t fun p=>o1319 g a8 u4 a0 p
 have u10:=t fun p=>o1395 g u4 u6 p u7
 have u11:=f fun p=>o464 g a5 u9 p
 have u12:=f fun p=>o457 g a5 p u10
 have u13:=f fun p=>o1425 g u5 p u11 a3
 have u14:=t fun p=>o791 g a6 a0 u12 p
 have u15:=t fun p=>o814 g a1 a2 p u13
 o1421 g u14 u15 a4 u8
private lemma r78 (g:Ctx):F g 3 6 9→F g 6 9 10→F g 12 13 15→F g 7 11 13→T g 2 5 7→F g 3 4 5→F g 5 7 10→T g 4 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1451 g p
 have u6:=f fun p=>o141 g a0 a1 p
 have u7:=t fun p=>r77 g p a0 a1 a2 a3 a4 a5 a6 a7
 have u8:=f fun p=>o247 g u0 u3 p
 have u9:=t fun p=>o1307 g a7 u2 p u3
 have u10:=f fun p=>o521 g p u4 u2
 have u11:=t fun p=>o1370 g u4 u2 p u3
 have u12:=f fun p=>o1448 g u4 p
 have u13:=f fun p=>o322 g p u5 u9
 have u14:=f fun p=>o424 g p u7 u11
 have u15:=f fun p=>o1413 g p u8 a3 u12
 have u16:=f fun p=>o865 g p u13 u14 u10
 have u17:=t fun p=>o677 g u16 a0 a1 p
 have u18:=t fun p=>o681 g u16 u6 u15 p
 o589 g u1 u17 u18
private lemma r79 (g:Ctx):F g 6 9 10→F g 7 11 13→F g 4 7 10→F g 3 4 7→F g 0 2 3→F g 12 13 15→F g 6 7 12→F g 3 4 5→T g 2 5 7→F g 5 7 10→T g 4 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=t fun p=>r78 g p a0 a5 a1 a8 a7 a9 a10
 have u7:=t fun p=>o256 g a0 p u1
 have u8:=f fun p=>o247 g u0 u2 p
 have u9:=t fun p=>o1307 g a10 u1 p u2
 have u10:=f fun p=>o521 g p u3 u1
 have u11:=t fun p=>o1370 g u3 u1 p u2
 have u12:=f fun p=>o1448 g u3 p
 have u13:=t fun p=>o252 g a6 p u4
 have u14:=f fun p=>o409 g p u6 u1
 have u15:=t fun p=>o1241 g u6 u4 a3 p
 have u16:=f fun p=>o322 g p u5 u9
 have u17:=f fun p=>o351 g p u5 u9
 have u18:=f fun p=>o1413 g p u8 a1 u12
 have u19:=f fun p=>o443 g u5 p u13
 have u20:=f fun p=>o458 g a8 p u13
 have u21:=f fun p=>o449 g u5 u15 p
 have u22:=t fun p=>o658 g a4 u14 p u18
 have u23:=t fun p=>o1168 g u6 a7 p u20
 have u24:=f fun p=>o1420 g p a6 u21 a5
 have u25:=t fun p=>o1180 g u22 a3 u19 p
 have u26:=f fun p=>o424 g p u23 u11
 have u27:=t fun p=>o659 g a4 u14 p u24
 have u28:=f fun p=>o1421 g u25 p a1 u12
 have u29:=t fun p=>o660 g u16 u26 u10 p
 have u30:=f fun p=>o862 g p u16 u26 u10
 have u31:=t fun p=>o1277 g u27 a3 a2 p
 have u32:=t fun p=>o639 g u30 p a0 u28
 have u33:=f fun p=>o1425 g u31 p u21 a5
 have u34:=t fun p=>o978 g u32 u17 u26 p
 have u35:=t fun p=>o1387 g u29 p u28 u33
 o523 g u34 u35 u7
private lemma r80 (g:Ctx):F g 7 11 13→T g 2 5 7→F g 3 4 7→T g 4 6 9→F g 0 2 3→F g 12 13 15→F g 6 7 12→F g 3 4 5→F g 10 11 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1451 g p
 have u5:=f fun p=>o247 g u0 u2 p
 have u6:=t fun p=>o1307 g a3 u1 p u2
 have u7:=f fun p=>o453 g p u3 u1
 have u8:=f fun p=>o521 g p u3 u1
 have u9:=t fun p=>o1370 g u3 u1 p u2
 have u10:=f fun p=>o1448 g u3 p
 have u11:=f fun p=>o322 g p u4 u6
 have u12:=f fun p=>o351 g p u4 u6
 have u13:=f fun p=>o439 g u4 u6 p
 have u14:=f fun p=>o1405 g p u5 a0 u10
 have u15:=f fun p=>o245 g u0 u13 p
 have u16:=t fun p=>o844 g u15 p a8 u10
 have u17:=f fun p=>o444 g u4 p u16
 have u18:=f fun p=>o459 g a1 p u16
 have u19:=t fun p=>r79 g p a0 u17 a2 a4 a5 a6 a7 a1 u18 a3
 have u20:=f fun p=>o525 g a3 u19 p
 have u21:=f fun p=>o1175 g p u19 a2 u17
 have u22:=t fun p=>o1301 g a3 u19 p u18
 have u23:=t fun p=>o780 g p u20 a8 u10
 have u24:=t fun p=>o657 g a4 p u21 u14
 have u25:=f fun p=>o424 g p u22 u9
 have u26:=t fun p=>o76 g p u7 u24
 have u27:=f fun p=>o954 g p u12 u25 u8
 have u28:=f fun p=>o400 g u26 p u9
 have u29:=t fun p=>o622 g p u27 u21 u14
 have u30:=t fun p=>o1016 g u23 p u28 u18
 o855 g u29 u30 u11 u25
private lemma r81 (g:Ctx):F g 9 10 11→F g 5 7 11→F g 10 11 13→F g 1 3 6→F g 3 6 9→F g 2 4 5→F g 0 2 4→F g 5 7 10→F g 3 5 10→F g 0 2 3→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1450 g p
 have u4:=t fun p=>o1451 g p
 have u5:=t fun p=>o661 g a6 a5 p a1
 have u6:=f fun p=>o217 g a1 u1 p
 have u7:=f fun p=>o521 g p u2 u0
 have u8:=t fun p=>o1370 g u2 u0 p u1
 have u9:=f fun p=>o1448 g u2 p
 have u10:=t fun p=>o1376 g u2 u3 a1 p
 have u11:=t fun p=>o662 g a6 a5 p u6
 have u12:=f fun p=>o478 g p u5 u8
 have u13:=t fun p=>o693 g p a0 a2 u9
 have u14:=t fun p=>o780 g p a0 a2 u9
 have u15:=f fun p=>o447 g u4 p u10
 have u16:=t fun p=>o161 g u11 u8 p
 have u17:=t fun p=>o649 g a9 p u12 u7
 have u18:=t fun p=>o924 g u13 a9 p a8
 have u19:=f fun p=>o393 g u17 p u16
 have u20:=f fun p=>o400 g u18 p u8
 have u21:=t fun p=>o1016 g u14 p u20 a7
 have u22:=f fun p=>o855 g p u21 a6 a5
 have u23:=t fun p=>o622 g u22 a3 a4 p
 have u24:=t fun p=>o921 g u13 u22 a3 p
 have u25:=t fun p=>o1410 g u23 p a2 u9
 o1208 g u24 u25 u19 u15
private lemma r82 (g:Ctx):T g 2 5 7→F g 1 2 7→F g 0 2 3→F g 10 11 13→T g 11 12 13→T g 4 6 9→F g 3 4 7→F g 3 4 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=f fun p=>o284 g p a4 a3
 have u7:=t fun p=>o175 g a5 u1 p
 have u8:=f fun p=>o528 g a5 u1 p
 have u9:=f fun p=>o247 g u0 u2 p
 have u10:=t fun p=>o1307 g a5 u1 p u2
 have u11:=f fun p=>o453 g p u3 u1
 have u12:=f fun p=>o521 g p u3 u1
 have u13:=t fun p=>o1370 g u3 u1 p u2
 have u14:=f fun p=>o1448 g u3 p
 have u15:=t fun p=>o1394 g u4 u0 u2 p
 have u16:=f fun p=>o49 g p u5 a1
 have u17:=t fun p=>o1380 g u3 u4 p u6
 have u18:=f fun p=>o530 g u7 p a4
 have u19:=f fun p=>o322 g p u5 u10
 have u20:=f fun p=>o439 g u5 u10 p
 have u21:=f fun p=>o595 g u15 a4 p
 have u22:=f fun p=>o254 g u9 u18 p
 have u23:=f fun p=>o245 g u0 u20 p
 have u24:=t fun p=>r80 g p a0 a6 a5 a2 u21 u22 a7 a3
 have u25:=t fun p=>o844 g u23 p a3 u14
 have u26:=f fun p=>o448 g u5 p u24
 have u27:=f fun p=>o463 g a0 p u24
 have u28:=f fun p=>o459 g a0 p u25
 have u29:=f fun p=>o1197 g p u17 a6 u26
 have u30:=f fun p=>o1200 g p u1 a6 u26
 have u31:=t fun p=>o1321 g a5 u4 u26 p
 have u32:=t fun p=>o1304 g a5 u1 p u27
 have u33:=f fun p=>o476 g p u31 a4
 have u34:=f fun p=>o424 g p u32 u13
 have u35:=f fun p=>o1032 g p u1 a1 u33
 have u36:=f fun p=>o862 g p u19 u34 u12
 have u37:=f fun p=>o954 g p u16 u34 u12
 have u38:=f fun p=>o15 g u36 u35 p
 have u39:=t fun p=>r81 g p u27 a3 u37 u30 u34 u19 u28 u29 a2
 have u40:=t fun p=>o645 g u38 p u8 u14
 have u41:=f fun p=>o525 g a5 p u39
 have u42:=t fun p=>o621 g p u37 u30 u41
 have u43:=t fun p=>o656 g a2 p u30 u41
 have u44:=f fun p=>o855 g u42 p u19 u34
 have u45:=t fun p=>o76 g p u11 u43
 have u46:=t fun p=>o1053 g u40 u44 p u27
 o400 g u45 u46 u13
private lemma r83 (g:Ctx):F g 5 7 10→F g 3 6 9→F g 1 3 6→F g 6 10 14→T g 4 6 9→T g 2 3 6→F g 2 5 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1443 g p
 have u1:=t fun p=>o1451 g p
 have u2:=f fun p=>o1095 g a5 p a6 a0
 have u3:=f fun p=>o93 g u1 p a6
 have u4:=t fun p=>o754 g a2 u2 a3 p
 have u5:=f fun p=>o1301 g a4 p u3 a0
 have u6:=f fun p=>o589 g u0 p u4
 o751 g a2 a1 u5 u6
private lemma r84 (g:Ctx):F g 3 6 9→F g 6 10 14→F g 1 3 6→F g 12 13 15→T g 7 10 12→T g 4 6 9→F g 2 5 7→F g 6 9 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=t fun p=>o1443 g p
 have u1:=f fun p=>o1446 g p
 have u2:=t fun p=>o1450 g p
 have u3:=t fun p=>o752 g a2 a0 a7 p
 have u4:=t fun p=>o721 g u1 p a0 a7
 have u5:=t fun p=>r83 g p a0 a2 a1 a5 u4 a6
 have u6:=f fun p=>o563 g u5 a4 p
 have u7:=t fun p=>o1437 g u3 p u6 a3
 have u8:=t fun p=>o258 g u2 u7 p
 have u9:=f fun p=>o526 g a5 p u7
 have u10:=f fun p=>o411 g u4 p u8
 have u11:=t fun p=>o751 g a2 a0 u9 p
 have u12:=t fun p=>o754 g a2 u10 a1 p
 o589 g u0 u11 u12
private lemma r85 (g:Ctx):T g 0 1 2→F g 3 4 7→F g 3 4 5→T g 4 6 9→T g 11 12 13→F g 0 2 3→F g 10 11 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>o284 g p a4 a6
 have u8:=f fun p=>o243 g u0 u1 p
 have u9:=f fun p=>o527 g a3 u2 p
 have u10:=f fun p=>o247 g u0 u3 p
 have u11:=t fun p=>o1307 g a3 u2 p u3
 have u12:=f fun p=>o1448 g u4 p
 have u13:=t fun p=>o1394 g u5 u0 u3 p
 have u14:=t fun p=>o1380 g u4 u5 p u7
 have u15:=t fun p=>o1395 g u5 u8 p u9
 have u16:=t fun p=>o105 g u6 u11 p
 have u17:=f fun p=>o439 g u6 u11 p
 have u18:=f fun p=>o440 g u6 u11 p
 have u19:=f fun p=>o574 g p u13 a4
 have u20:=f fun p=>o595 g u13 a4 p
 have u21:=f fun p=>o442 g u6 p u15
 have u22:=t fun p=>o104 g u16 u11 p
 have u23:=f fun p=>o245 g u0 u17 p
 have u24:=t fun p=>o1305 g a3 u2 p u19
 have u25:=f fun p=>o298 g a0 p u22
 have u26:=t fun p=>o844 g u23 p a6 u12
 have u27:=t fun p=>o95 g u16 u24 p
 have u28:=f fun p=>r82 g p u25 a5 a6 a4 a3 a1 a2
 have u29:=f fun p=>o444 g u6 p u26
 have u30:=t fun p=>r76 g p a2 a3 u26 a4
 have u31:=f fun p=>o295 g a0 p u27
 have u32:=t fun p=>o92 g p u28 u6
 have u33:=f fun p=>o93 g u6 p u28
 have u34:=t fun p=>o1320 g a3 u5 u29 p
 have u35:=t fun p=>o1256 g u30 p u0 u18
 have u36:=f fun p=>o426 g u32 p u14
 have u37:=t fun p=>o1304 g a3 u2 u33 p
 have u38:=f fun p=>o959 g p u35 u31 u28
 have u39:=f fun p=>o566 g u37 p a4
 have u40:=t fun p=>o1254 g u30 a1 p u39
 have u41:=f fun p=>o448 g u6 u40 p
 have u42:=f fun p=>o1405 g p u10 u41 u12
 have u43:=f fun p=>o1413 g p u10 u41 u12
 have u44:=t fun p=>r84 g p u43 u38 u20 u34 a3 u28 u42
 have u45:=f fun p=>o409 g p u44 u2
 have u46:=t fun p=>o1168 g u44 a2 u33 p
 have u47:=f fun p=>o1174 g u44 p a2 u36
 have u48:=t fun p=>o658 g a5 u45 p u43
 have u49:=t fun p=>o256 g u47 p u2
 have u50:=t fun p=>o1180 g u48 a1 u21 p
 o560 g u46 u50 u49
private lemma r86 (g:Ctx):T g 3 6 9→F g 3 4 7→T g 2 4 5→F g 0 1 2→F g 3 4 5→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>o243 g u0 u1 p
 have u9:=f fun p=>o409 g p a0 u2
 have u10:=f fun p=>o508 g a0 u2 p
 have u11:=t fun p=>o1198 g a0 u2 a4 p
 have u12:=t fun p=>o1370 g u5 u2 p u4
 have u13:=f fun p=>o1448 g u5 p
 have u14:=t fun p=>o604 g a3 u3 u9 p
 have u15:=t fun p=>o1395 g u6 u8 p u10
 have u16:=f fun p=>o427 g a2 u11 p
 have u17:=f fun p=>o424 g a2 p u12
 have u18:=f fun p=>o442 g u7 p u15
 have u19:=t fun p=>o1168 g a0 a4 u17 p
 have u20:=t fun p=>o1276 g u14 a1 u18 p
 o1384 g u19 u20 u16 u13
private lemma r87 (g:Ctx):F g 6 9 10→F g 6 10 14→F g 0 3 6→F g 3 6 9→False:=
 fun a0 a1 a2 a3=>
 have u0:=t fun p=>o1443 g p
 have u1:=f fun p=>o141 g a3 a0 p
 have u2:=t fun p=>o677 g a2 a3 a0 p
 have u3:=t fun p=>o681 g a2 u1 a1 p
 o589 g u0 u2 u3
private lemma r88 (g:Ctx):T g 4 9 11→T g 4 6 7→T g 11 12 13→F g 10 11 13→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=f fun p=>o535 g a0 p a2
 have u7:=t fun p=>r47 g p a0 a1 a2 a3
 have u8:=t fun p=>r75 g p a0 a1 a2 a3
 have u9:=f fun p=>o247 g u0 u2 p
 have u10:=t fun p=>o208 g u3 u1 p
 have u11:=f fun p=>o521 g p u3 u1
 have u12:=t fun p=>o1370 g u3 u1 p u2
 have u13:=f fun p=>o1448 g u3 p
 have u14:=t fun p=>o1394 g u4 u0 u2 p
 have u15:=f fun p=>o379 g p u8 u1
 have u16:=f fun p=>o433 g p u8 u1
 have u17:=t fun p=>o1307 g u8 u1 p u2
 have u18:=f fun p=>o552 g u10 p a2
 have u19:=f fun p=>o574 g p u14 a2
 have u20:=f fun p=>o595 g u14 a2 p
 have u21:=f fun p=>o322 g p u5 u17
 have u22:=f fun p=>o351 g p u5 u17
 have u23:=f fun p=>o393 g u7 p u17
 have u24:=f fun p=>o439 g u5 u17 p
 have u25:=f fun p=>o254 g u9 u18 p
 have u26:=t fun p=>o1305 g u8 u1 p u19
 have u27:=f fun p=>o21 g p u7 u21
 have u28:=f fun p=>o47 g u22 u15 p
 have u29:=f fun p=>o245 g u0 u24 p
 have u30:=f fun p=>o388 g u7 p u26
 have u31:=t fun p=>o844 g u29 p a3 u13
 have u32:=f fun p=>r85 g p u23 u30 u8 a2 u27 a3
 have u33:=f fun p=>o444 g u5 p u31
 have u34:=t fun p=>r76 g p u30 u8 u31 a2
 have u35:=t fun p=>o612 g u32 u22 p u11
 have u36:=f fun p=>o863 g p u32 u22 u16
 have u37:=t fun p=>o1320 g u8 u4 u33 p
 have u38:=t fun p=>o154 g p u6 u34
 have u39:=f fun p=>o424 g u35 p u12
 have u40:=f fun p=>r86 g p u23 u35 u32 u30
 have u41:=t fun p=>o1215 g u38 u30 u39 p
 have u42:=f fun p=>o566 g u41 p a2
 have u43:=t fun p=>o1254 g u34 u23 p u42
 have u44:=f fun p=>o448 g u5 u43 p
 have u45:=f fun p=>o1405 g p u9 u44 u13
 have u46:=f fun p=>o1413 g p u9 u44 u13
 have u47:=f fun p=>r80 g u44 p u23 u8 u27 u20 u25 u30 a3
 have u48:=t fun p=>o618 g u32 u28 p u45
 have u49:=t fun p=>o679 g u36 u40 u45 p
 have u50:=t fun p=>r87 g p u46 u36 u40
 have u51:=f fun p=>o471 g u48 u50 p
 have u52:=t fun p=>o1109 g u48 u50 u47 p
 have u53:=t fun p=>o1437 g u49 u51 p u20
 o563 g u52 u37 u53
private lemma r89 (g:Ctx):T g 6 9 10→F g 0 2 3→T g 11 12 13→T g 4 6 7→F g 10 11 13→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=f fun p=>o284 g p a2 a4
 have u7:=f fun p=>r88 g p a3 a2 a4
 have u8:=f fun p=>o579 g u2 p a2
 have u9:=f fun p=>o247 g u0 u3 p
 have u10:=f fun p=>o1388 g a0 p u0 u3
 have u11:=f fun p=>o541 g u4 a0 p
 have u12:=f fun p=>o544 g u4 u2 p
 have u13:=f fun p=>o1448 g u4 p
 have u14:=t fun p=>o1394 g u5 u0 u3 p
 have u15:=t fun p=>o1380 g u4 u5 p u6
 have u16:=f fun p=>o1323 g p u5 u7 u8
 have u17:=t fun p=>o690 g p u7 u12 u13
 have u18:=t fun p=>o774 g p u7 u12 u13
 have u19:=t fun p=>o788 g p u7 u12 u13
 have u20:=t fun p=>o807 g p u7 u12 u13
 have u21:=t fun p=>o837 g p u10 a4 u13
 have u22:=t fun p=>o276 g p u6 u14
 have u23:=f fun p=>o574 g p u14 a2
 have u24:=f fun p=>o595 g u14 a2 p
 have u25:=t fun p=>o32 g p u16 u17
 have u26:=t fun p=>o901 g u17 p u0 u1
 have u27:=t fun p=>o64 g p u16 u18
 have u28:=f fun p=>o398 g p u20 u21
 have u29:=f fun p=>o233 g p u15 u23
 have u30:=f fun p=>o341 g u25 a3 p
 have u31:=f fun p=>r37 g p u28 a4 a2 a0
 have u32:=t fun p=>o1107 g u19 u21 p u29
 have u33:=t fun p=>o844 g u30 p a4 u13
 have u34:=t fun p=>o1172 g u20 u21 u31 p
 have u35:=t fun p=>o225 g u34 u15 p
 have u36:=f fun p=>o459 g p u34 u33
 have u37:=t fun p=>r45 g p u16 u34 u22 u11 u24 u28 u32 u33 a3 a1 u20
 have u38:=f fun p=>o566 g u35 p a2
 have u39:=t fun p=>o962 g u27 a3 p u36
 have u40:=t fun p=>o1405 g u37 u9 p u13
 have u41:=f fun p=>o295 g p u39 u32
 r46 g u41 u40 u38 a3 u16 u20 u24 u26 u28
private lemma r90 (g:Ctx):F g 3 6 9→T g 4 6 7→T g 11 12 13→F g 10 11 13→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1443 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=f fun p=>r88 g p a1 a2 a3
 have u9:=f fun p=>o579 g u3 p a2
 have u10:=f fun p=>o132 g p u6 a0
 have u11:=f fun p=>o453 g p u6 u3
 have u12:=f fun p=>o544 g u6 u3 p
 have u13:=t fun p=>o1370 g u6 u3 p u5
 have u14:=f fun p=>o1448 g u6 p
 have u15:=f fun p=>o546 g u6 u7 p
 have u16:=t fun p=>o1394 g u7 u0 u5 p
 have u17:=f fun p=>o197 g u8 u9 p
 have u18:=f fun p=>o1323 g p u7 u8 u9
 have u19:=f fun p=>o286 g a3 u14 p
 have u20:=t fun p=>o690 g p u8 u12 u14
 have u21:=t fun p=>o774 g p u8 u12 u14
 have u22:=t fun p=>o807 g p u8 u12 u14
 have u23:=f fun p=>o1359 g p u8 u12 u14
 have u24:=f fun p=>o574 g p u16 a2
 have u25:=f fun p=>o595 g u16 a2 p
 have u26:=f fun p=>o285 g u19 u14 p
 have u27:=t fun p=>o32 g p u18 u20
 have u28:=t fun p=>o64 g p u18 u21
 have u29:=t fun p=>o969 g u21 u4 p u10
 have u30:=t fun p=>o970 g u21 u4 p a0
 have u31:=t fun p=>o119 g p a0 u22
 have u32:=t fun p=>o1167 g u22 p u0 u1
 have u33:=f fun p=>o1369 g p u17 u15 u25
 have u34:=f fun p=>o341 g u27 a1 p
 have u35:=f fun p=>o308 g p u28 a1
 have u36:=f fun p=>o400 g u29 p u13
 have u37:=f fun p=>o390 g p u31 a1
 have u38:=f fun p=>o318 g p u30 u32
 have u39:=t fun p=>o844 g u34 p a3 u14
 have u40:=t fun p=>o711 g u4 u37 p u23
 have u41:=t fun p=>o715 g u4 u37 p u33
 have u42:=f fun p=>r89 g p u38 a2 a1 a3
 have u43:=t fun p=>o1273 g u41 p u12 u14
 have u44:=f fun p=>o141 g a0 u42 p
 have u45:=t fun p=>o1268 g u41 a0 u42 p
 have u46:=f fun p=>o140 g u44 u42 p
 have u47:=f fun p=>o589 g u2 u45 p
 have u48:=t fun p=>o636 g u35 p u23 u47
 have u49:=t fun p=>o997 g u48 u4 p u46
 have u50:=t fun p=>o1001 g u48 p a0 u42
 have u51:=t fun p=>o1119 g u49 u43 p u24
 have u52:=t fun p=>o1121 g u49 u43 p u5
 have u53:=f fun p=>o305 g p u50 u32
 have u54:=t fun p=>r27 g u28 u51 u18 p a1 u22 u25 u37 u42 u36 u26 u39
 have u55:=f fun p=>o476 g p u54 a2
 have u56:=f fun p=>o566 g p u54 a2
 have u57:=t fun p=>o1118 g u49 u43 p u56
 have u58:=f fun p=>o1195 g u40 p u36 u56
 have u59:=f fun p=>o353 g p u57 u13
 have u60:=t fun p=>o692 g p u58 a3 u14
 have u61:=t fun p=>o867 g u27 p u59 u11
 have u62:=t fun p=>o915 g u60 u53 p u46
 have u63:=f fun p=>o298 g u61 p u52
 o1024 g u62 u43 u63 u55
private lemma r91 (g:Ctx):T g 4 6 7→F g 10 11 13→T g 11 12 13→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=f fun p=>r88 g p a0 a2 a1
 have u7:=t fun p=>r90 g p a0 a2 a1
 have u8:=f fun p=>o579 g u1 p a2
 have u9:=f fun p=>o496 g p u4 u1
 have u10:=f fun p=>o544 g u4 u1 p
 have u11:=t fun p=>o1370 g u4 u1 p u3
 have u12:=f fun p=>o1448 g u4 p
 have u13:=t fun p=>o1394 g u5 u0 u3 p
 have u14:=f fun p=>o174 g p u1 u6
 have u15:=f fun p=>o409 g p u7 u1
 have u16:=t fun p=>o1201 g u7 u1 p u6
 have u17:=t fun p=>o1245 g u7 u5 p u8
 have u18:=f fun p=>o1323 g p u5 u6 u8
 have u19:=f fun p=>o286 g a1 u12 p
 have u20:=t fun p=>o774 g p u6 u10 u12
 have u21:=f fun p=>o518 g p u13 a2
 have u22:=f fun p=>o574 g p u13 a2
 have u23:=f fun p=>o595 g u13 a2 p
 have u24:=t fun p=>o1199 g u7 u1 p u14
 have u25:=f fun p=>o285 g u19 u12 p
 have u26:=t fun p=>o64 g p u18 u20
 have u27:=f fun p=>o149 g p u17 u21
 have u28:=t fun p=>o1203 g u7 u1 p u22
 have u29:=f fun p=>o71 g p u24 u15
 have u30:=f fun p=>o480 g u24 a0 p
 have u31:=t fun p=>o955 g u26 u2 p u9
 have u32:=t fun p=>o972 g u20 u2 p u27
 have u33:=t fun p=>o844 g u30 p a1 u12
 have u34:=f fun p=>o316 g p u31 u28
 have u35:=f fun p=>o400 g u31 p u11
 have u36:=t fun p=>o81 g u32 u28 p
 have u37:=f fun p=>r89 g p u34 a2 a0 a1
 have u38:=t fun p=>o1202 g u7 u1 u35 p
 have u39:=t fun p=>r27 g u26 u36 u18 p a0 u16 u23 u29 u37 u35 u25 u33
 o566 g u38 u39 a2
private lemma r92 (g:Ctx):T g 3 6 9→T g 0 4 10→T g 11 12 13→F g 6 9 10→T g 1 6 7→T g 2 3 5→T g 7 11 13→T g 2 3 8→T g 1 4 10→T g 0 4 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6 _a7 a8 a9=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=f fun p=>o370 g p a0 u1
 have u7:=f fun p=>o409 g p a0 u1
 have u8:=t fun p=>o1370 g u4 u1 p u3
 have u9:=t fun p=>o1394 g u5 u0 u3 p
 have u10:=f fun p=>o39 g u2 u6 p
 have u11:=t fun p=>o866 g a9 p u2 u7
 have u12:=f fun p=>o400 g a5 p u8
 have u13:=f fun p=>o574 g p u9 a2
 have u14:=t fun p=>o1000 g a8 u10 p a3
 have u15:=t fun p=>o1202 g a0 u1 u12 p
 have u16:=t fun p=>o1203 g a0 u1 p u13
 have u17:=t fun p=>o1134 g u14 u1 p u13
 have u18:=t fun p=>o230 g u15 a6 p
 have u19:=f fun p=>o566 g u15 p a2
 have u20:=f fun p=>o316 g p a5 u16
 have u21:=f fun p=>o295 g u11 p u17
 have u22:=t fun p=>o229 g u18 a6 p
 have u23:=t fun p=>o1244 g a0 u5 p u19
 have u24:=f fun p=>o404 g a5 p u22
 have u25:=f fun p=>o420 g p u23 a6
 have u26:=t fun p=>o1243 g a0 u5 u24 p
 have u27:=f fun p=>o871 g p a4 u20 u25
 have u28:=f fun p=>o469 g p u26 a2
 have u29:=t fun p=>o916 g a1 u27 p a3
 o1031 g u29 u1 u21 u28
private lemma r93 (g:Ctx):T g 0 1 2→T g 1 2 5→F g 6 9 10→T g 1 4 10→F g 5 8 11→T g 2 6 7→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o295 g a0 a1 p
 have u2:=f fun p=>o297 g a0 p a5
 have u3:=f fun p=>o1134 g p u0 u1 a4
 o1000 g a3 u2 u3 a2
private lemma r94 (g:Ctx):T g 5 7 11→T g 3 4 10→F g 6 9 10→T g 7 11 13→T g 3 6 7→T g 0 3 6→T g 0 4 10→T g 1 4 10→T g 2 6 7→T g 1 3 6→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=f fun p=>o463 g p a0 a3
 have u7:=t fun p=>o30 g a5 a4 p
 have u8:=f fun p=>o305 g p a9 a4
 have u9:=f fun p=>o566 g a0 p a10
 have u10:=t fun p=>o259 g a2 p u5
 have u11:=f fun p=>o546 g u4 u5 p
 have u12:=t fun p=>o1394 g u5 u0 u3 p
 have u13:=t fun p=>o959 g a9 a4 p u6
 have u14:=f fun p=>o340 g u7 p a3
 have u15:=f fun p=>o0 g u8 u2 p
 have u16:=f fun p=>o574 g p u12 a10
 have u17:=f fun p=>o1249 g p u10 u14 u9
 have u18:=f fun p=>r93 g p u13 a2 a7 u16 a8
 have u19:=t fun p=>o917 g a6 u15 p u17
 have u20:=t fun p=>o877 g a5 a4 u18 p
 have u21:=f fun p=>o360 g u20 p a3
 have u22:=f fun p=>o1140 g u19 p u21 u9
 have u23:=f fun p=>o1153 g p u5 u21 u9
 have u24:=f fun p=>o1274 g p u22 u11 u1
 have u25:=f fun p=>o1092 g p a1 u23 a2
 o600 g u18 u2 u25 u24
private lemma r95 (g:Ctx):F g 0 1 2→F g 4 14 15→F g 10 11 13→T g 3 4 9→F g 5 7 11→T g 0 4 10→T g 0 4 6→False:=
 fun a0 _a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o914 g a5 a0 u2 p
 have u6:=f fun p=>o247 g u0 u3 p
 have u7:=f fun p=>o453 g p u4 u1
 have u8:=t fun p=>o1370 g u4 u1 p u3
 have u9:=f fun p=>o1448 g u4 p
 have u10:=t fun p=>o251 g u6 p u1
 have u11:=t fun p=>o867 g a6 a0 p u7
 have u12:=f fun p=>o223 g p u10 a4
 have u13:=f fun p=>o353 g u11 p u8
 have u14:=f fun p=>o1088 g p a3 u13 u12
 have u15:=f fun p=>o1123 g u5 p u13 a4
 have u16:=t fun p=>o600 g a0 u2 u14 p
 o1275 g u16 u15 a2 u9
private lemma r96 (g:Ctx):F g 10 11 13→T g 11 12 13→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=f fun p=>o284 g p a1 a0
 have u8:=f fun p=>r91 g p a0 a1
 have u9:=f fun p=>o579 g u2 p a1
 have u10:=t fun p=>o1389 g u2 u0 u1 p
 have u11:=f fun p=>o247 g u0 u4 p
 have u12:=f fun p=>o453 g p u5 u2
 have u13:=f fun p=>o496 g p u5 u2
 have u14:=f fun p=>o544 g u5 u2 p
 have u15:=t fun p=>o1370 g u5 u2 p u4
 have u16:=f fun p=>o1448 g u5 p
 have u17:=f fun p=>o546 g u5 u6 p
 have u18:=t fun p=>o1394 g u6 u0 u4 p
 have u19:=t fun p=>o685 g p u8 u0 u1
 have u20:=t fun p=>o763 g p u8 u0 u1
 have u21:=t fun p=>o793 g p u8 u0 u1
 have u22:=f fun p=>o1313 g p u8 u0 u4
 have u23:=f fun p=>o1316 g p u8 u0 u4
 have u24:=t fun p=>o829 g u8 u11 p u16
 have u25:=t fun p=>o276 g p u7 u18
 have u26:=f fun p=>o518 g p u18 a1
 have u27:=f fun p=>o574 g p u18 a1
 have u28:=f fun p=>o595 g u18 a1 p
 have u29:=t fun p=>o955 g u20 u3 p u13
 have u30:=f fun p=>o197 g u22 u9 p
 have u31:=t fun p=>o774 g p u22 u14 u16
 have u32:=t fun p=>o788 g p u22 u14 u16
 have u33:=t fun p=>o807 g p u22 u14 u16
 have u34:=t fun p=>o692 g p u23 a0 u16
 have u35:=t fun p=>o777 g p u23 a0 u16
 have u36:=t fun p=>o809 g p u23 a0 u16
 have u37:=f fun p=>o556 g u15 p u25
 have u38:=f fun p=>o150 g p u10 u26
 have u39:=f fun p=>o1369 g p u30 u17 u28
 have u40:=t fun p=>o976 g u31 p u0 u1
 have u41:=t fun p=>o1090 g u32 p u0 u1
 have u42:=t fun p=>o1167 g u33 p u0 u1
 have u43:=f fun p=>o1303 g p u8 u0 u37
 have u44:=t fun p=>o972 g u31 u3 p u38
 have u45:=t fun p=>o837 g u43 p a0 u16
 have u46:=f fun p=>o540 g u5 p u45
 have u47:=f fun p=>r92 g p u34 a1 u46 u40 u29 u24 u44 u35 u19
 have u48:=f fun p=>o141 g u47 u46 p
 have u49:=t fun p=>o918 g u34 p u47 u46
 have u50:=t fun p=>o1001 g u35 p u47 u46
 have u51:=f fun p=>o140 g u48 u46 p
 have u52:=f fun p=>o305 g p u50 u42
 have u53:=f fun p=>r94 g p u36 u46 u24 u42 u49 u34 u35 u41 u50 a1
 have u54:=t fun p=>o915 g u34 u52 p u51
 have u55:=t fun p=>o1376 g u5 u6 u53 p
 have u56:=t fun p=>r95 g p u39 a0 u33 u53 u34 u19
 have u57:=f fun p=>o476 g p u55 a1
 have u58:=f fun p=>o297 g u56 p u41
 have u59:=f fun p=>r93 g u56 p u46 u35 u27 u41
 have u60:=t fun p=>o1000 g u35 u58 p u46
 have u61:=f fun p=>o952 g p u21 u59 u12
 have u62:=t fun p=>o1135 g u60 u2 p u4
 have u63:=t fun p=>o620 g u52 u61 p u39
 have u64:=f fun p=>o298 g u56 p u62
 have u65:=t fun p=>o1273 g u63 p u14 u16
 o1024 g u54 u65 u64 u57
private lemma r97 (g:Ctx):T g 3 4 9→F g 0 2 5→F g 3 6 9→F g 10 11 12→F g 1 2 5→F g 0 1 4→T g 11 12 13→F g 6 7 10→T g 2 3 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=t fun p=>o1443 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o119 g p a2 a0
 have u8:=t fun p=>r96 g p a6
 have u9:=f fun p=>o579 g u2 p a6
 have u10:=f fun p=>o346 g p u5 u2
 have u11:=f fun p=>o453 g p u5 u2
 have u12:=f fun p=>o544 g u5 u2 p
 have u13:=t fun p=>o1370 g u5 u2 p u4
 have u14:=f fun p=>o1448 g u5 p
 have u15:=f fun p=>o546 g u5 u6 p
 have u16:=t fun p=>o1380 g u5 u6 p a3
 have u17:=f fun p=>o586 g u0 p u8
 have u18:=f fun p=>o29 g a1 u10 p
 have u19:=f fun p=>o859 g p u7 a1 u11
 have u20:=f fun p=>o400 g a8 p u13
 have u21:=f fun p=>o468 g p u16 u8
 have u22:=t fun p=>o256 g p u17 u2
 have u23:=f fun p=>r19 g a0 u8 a7 a6 a8 u20 p
 have u24:=t fun p=>o207 g u5 u22 p
 have u25:=f fun p=>o198 g u23 u12 p
 have u26:=t fun p=>o634 g a5 p u23 u9
 have u27:=t fun p=>o690 g p u23 u12 u14
 have u28:=f fun p=>o550 g u24 p u8
 have u29:=f fun p=>o199 g u25 u15 p
 have u30:=t fun p=>o970 g u26 u3 p a2
 have u31:=t fun p=>o667 g u18 p u28 a3
 have u32:=t fun p=>o637 g a5 p u29 u1
 have u33:=t fun p=>o675 g u19 p u29 u1
 have u34:=t fun p=>o86 g u30 u31 p
 have u35:=t fun p=>o1250 g u33 p u28 a3
 have u36:=f fun p=>o423 g u34 p u8
 have u37:=f fun p=>o983 g p u35 a4 u21
 have u38:=t fun p=>o1071 g u32 p u36 a3
 have u39:=t fun p=>o900 g u27 p u37 a2
 o902 g u39 u38 a1 u21
private lemma r98 (g:Ctx):T g 2 5 7→T g 1 4 10→F g 4 10 11→F g 3 6 9→T g 11 12 13→F g 1 2 5→F g 5 7 11→T g 0 1 2→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>o1451 g p
 have u9:=t fun p=>r96 g p a4
 have u10:=f fun p=>o453 g p u6 u3
 have u11:=t fun p=>o1370 g u6 u3 p u5
 have u12:=f fun p=>o546 g u6 u7 p
 have u13:=t fun p=>o1376 g u6 u7 a6 p
 have u14:=f fun p=>o292 g a7 p u8
 have u15:=f fun p=>o586 g u1 p u9
 have u16:=t fun p=>o998 g a1 a5 u10 p
 have u17:=f fun p=>o324 g p a0 u11
 have u18:=f fun p=>o454 g a0 u11 p
 have u19:=t fun p=>o275 g u13 a4 p
 have u20:=f fun p=>o550 g u16 p u9
 have u21:=f fun p=>o245 g u0 u18 p
 have u22:=t fun p=>o1390 g u3 u0 u18 p
 have u23:=t fun p=>o274 g u19 a4 p
 have u24:=f fun p=>o590 g u22 p a4
 have u25:=f fun p=>o464 g a0 p u23
 have u26:=t fun p=>o270 g p u24 u13
 have u27:=t fun p=>o734 g u14 p a2 u24
 have u28:=f fun p=>o1324 g p u7 a2 u24
 have u29:=t fun p=>o1380 g u6 u7 p u24
 have u30:=f fun p=>o227 g p u26 u25
 have u31:=f fun p=>o468 g p u29 u9
 have u32:=f fun p=>o505 g p u29 u9
 have u33:=f fun p=>o903 g p a1 u17 u31
 have u34:=t fun p=>o996 g a1 u4 p u32
 have u35:=f fun p=>o22 g p u34 u17
 have u36:=f fun p=>o400 g u34 p u11
 have u37:=f fun p=>r97 g p u17 a3 u24 a5 u33 a4 u21 u34
 have u38:=t fun p=>o805 g u37 p u15 u24
 have u39:=t fun p=>o808 g u37 p u12 u2
 have u40:=t fun p=>o65 g a1 u38 p
 have u41:=t fun p=>o1334 g u39 p u20 u24
 have u42:=f fun p=>o904 g p u40 u17 u31
 have u43:=f fun p=>o988 g p u41 a5 u31
 have u44:=f fun p=>o1169 g p u41 u36 u30
 have u45:=t fun p=>o646 g u42 p u12 u2
 have u46:=f fun p=>o897 g p u33 u43 u28
 have u47:=t fun p=>o650 g u35 p u44 u28
 have u48:=t fun p=>o683 g u46 p u12 u2
 have u49:=t fun p=>o74 g u47 u27 p
 have u50:=t fun p=>o1255 g u48 p a2 u24
 have u51:=f fun p=>o423 g u49 p u9
 have u52:=f fun p=>o981 g p u50 a5 u31
 have u53:=t fun p=>o1080 g u45 p u51 u24
 have u54:=t fun p=>o619 g p u52 u44 u28
 o902 g u54 u53 u17 u31
private lemma r99 (g:Ctx):T g 2 3 4→T g 5 7 10→F g 8 10 13→F g 6 11 12→F g 1 3 6→F g 5 7 11→F g 2 5 7→F g 3 6 9→T g 0 1 9→T g 3 9 12→T g 3 4 5→T g 3 4 7→T g 4 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1450 g p
 have u4:=f fun p=>o313 g p a0 a10
 have u5:=f fun p=>o394 g a0 a11 p
 have u6:=f fun p=>o390 g a0 p a12
 have u7:=f fun p=>o1448 g u2 p
 have u8:=t fun p=>o1394 g u3 u0 u1 p
 have u9:=t fun p=>o889 g a8 u4 p a7
 have u10:=t fun p=>o1253 g a9 u6 p a3
 have u11:=f fun p=>o1114 g u9 p a6 a5
 have u12:=t fun p=>o755 g a4 u11 a3 p
 have u13:=t fun p=>o756 g a4 u11 p u7
 have u14:=t fun p=>o1428 g u8 u12 a2 p
 have u15:=t fun p=>o1340 g u10 u13 u5 p
 o564 g a1 u15 u14
private lemma r100 (g:Ctx):T g 1 4 10→F g 3 6 9→F g 5 7 11→T g 11 12 13→F g 1 2 5→F g 4 10 11→T g 0 1 2→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r22 g p
 have u9:=f fun p=>r98 g p a0 a5 a1 a3 a4 a2 a6
 have u10:=f fun p=>o579 g u2 p a3
 have u11:=t fun p=>o208 g u5 u2 p
 have u12:=f fun p=>o544 g u5 u2 p
 have u13:=t fun p=>o1370 g u5 u2 p u4
 have u14:=f fun p=>o1448 g u5 p
 have u15:=f fun p=>o546 g u5 u6 p
 have u16:=t fun p=>o1394 g u6 u0 u4 p
 have u17:=f fun p=>o93 g u7 p u9
 have u18:=t fun p=>o999 g a0 a4 u9 p
 have u19:=f fun p=>o1044 g p a4 u9 a2
 have u20:=t fun p=>o1379 g u5 u6 p u10
 have u21:=f fun p=>o552 g u11 p a3
 have u22:=f fun p=>o1304 g p u2 u17 a2
 have u23:=f fun p=>o225 g u18 p a2
 have u24:=t fun p=>o645 g p u19 u12 u14
 have u25:=f fun p=>o222 g p u20 a2
 have u26:=t fun p=>o1380 g u5 u6 u23 p
 have u27:=f fun p=>o966 g p a4 u9 u25
 have u28:=f fun p=>o973 g p a4 u9 u25
 have u29:=f fun p=>o590 g p u26 a3
 have u30:=t fun p=>o7 g p u27 u24
 have u31:=t fun p=>o758 g u27 p u12 u14
 have u32:=t fun p=>o759 g u27 p u15 u1
 have u33:=t fun p=>o12 g p u28 u24
 have u34:=t fun p=>o774 g u28 p u12 u14
 have u35:=t fun p=>o1390 g u2 u0 p u29
 have u36:=t fun p=>o1215 g u31 p u17 a2
 have u37:=t fun p=>o1221 g u31 p u0 u4
 have u38:=t fun p=>o1313 g u34 p u0 u4
 have u39:=f fun p=>o439 g u7 p u35
 have u40:=f fun p=>o497 g p u13 u35
 have u41:=f fun p=>o557 g u13 u35 p
 have u42:=f fun p=>o305 g u30 p u37
 have u43:=f fun p=>o308 g u33 p u38
 have u44:=t fun p=>o1219 g u31 p u39 u4
 have u45:=t fun p=>o717 g u3 p u40 u25
 have u46:=f fun p=>o1190 g p u34 u40 a2
 have u47:=f fun p=>r99 g p u18 u41 u21 u42 a2 u9 a1 u24 u32 u36 u44 u38
 have u48:=t fun p=>o698 g u3 u47 p u22
 have u49:=t fun p=>o888 g u24 p u47 u46
 have u50:=f fun p=>o1187 g u48 p u40 a2
 have u51:=f fun p=>o317 g u49 u45 p
 have u52:=f fun p=>o318 g u49 p u37
 have u53:=t fun p=>o770 g u43 u50 u21 p
 have u54:=t fun p=>o771 g u43 u50 p u14
 have u55:=t fun p=>o724 g u3 u52 p u21
 have u56:=t fun p=>o1428 g u16 u53 u41 p
 have u57:=t fun p=>o1266 g u55 u54 u51 p
 o578 g u57 u56 u8
private lemma r101 (g:Ctx):T g 2 3 5→T g 0 2 5→T g 11 12 13→T g 4 9 12→T g 3 6 11→F g 1 4 6→F g 1 2 4→F g 5 7 11→T g 3 4 6→T g 0 2 3→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r22 g p
 have u9:=t fun p=>r96 g p a2
 have u10:=f fun p=>o513 g a4 p a2
 have u11:=f fun p=>o315 g a9 a0 p
 have u12:=f fun p=>o316 g a9 a0 p
 have u13:=f fun p=>o317 g a9 a0 p
 have u14:=f fun p=>o319 g a9 p a4
 have u15:=f fun p=>o579 g u2 p a2
 have u16:=f fun p=>o217 g a7 u4 p
 have u17:=t fun p=>o1370 g u5 u2 p u4
 have u18:=f fun p=>o1448 g u5 p
 have u19:=t fun p=>o1394 g u6 u0 u4 p
 have u20:=f fun p=>o586 g u1 p u9
 have u21:=f fun p=>o1187 g a8 p u11 a7
 have u22:=f fun p=>o1202 g p u2 u11 a7
 have u23:=t fun p=>o197 g p u15 a3
 have u24:=t fun p=>o256 g p u20 u2
 have u25:=t fun p=>o731 g a6 p u21 u10
 have u26:=t fun p=>o770 g a5 u21 u10 p
 have u27:=t fun p=>o771 g a5 u21 p u18
 have u28:=t fun p=>o721 g u3 u14 u22 p
 have u29:=t fun p=>o207 g u5 u24 p
 have u30:=t fun p=>o1265 g a4 u27 u12 p
 have u31:=t fun p=>o1266 g a4 u27 u13 p
 have u32:=f fun p=>o550 g u29 p u9
 have u33:=f fun p=>o327 g a1 p u30
 have u34:=f fun p=>o576 g u30 p u8
 have u35:=f fun p=>o578 g u31 p u8
 have u36:=t fun p=>o1401 g u28 u0 p u34
 have u37:=t fun p=>o1428 g u19 u26 p u35
 have u38:=f fun p=>o441 g u7 p u36
 have u39:=f fun p=>o557 g u17 p u37
 have u40:=t fun p=>o1314 g u23 u38 u39 p
 have u41:=f fun p=>o234 g p u40 u16
 have u42:=f fun p=>o590 g u40 p a2
 have u43:=f fun p=>o1104 g u25 p u33 u41
 o768 g a5 u43 u32 u42
private lemma r102 (g:Ctx):F g 2 5 7→F g 1 4 6→F g 4 10 11→T g 11 12 13→F g 1 2 4→F g 5 7 11→F g 3 6 9→F g 2 3 4→F g 3 4 9→F g 1 2 5→False:=
 fun a0 a1 a2 a3 a4 a5 _a6 a7 a8 a9=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1443 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r96 g p a3
 have u9:=f fun p=>o36 g a4 a7 p
 have u10:=t fun p=>o737 g a9 a0 a5 p
 have u11:=t fun p=>o738 g a9 a0 a5 p
 have u12:=f fun p=>o1044 g p a9 a0 a5
 have u13:=t fun p=>o736 g a9 a0 p u1
 have u14:=f fun p=>o579 g u3 p a3
 have u15:=t fun p=>o708 g u4 a7 a8 p
 have u16:=t fun p=>o208 g u5 u3 p
 have u17:=f fun p=>o544 g u5 u3 p
 have u18:=f fun p=>o1448 g u5 p
 have u19:=f fun p=>o93 g u7 p a0
 have u20:=f fun p=>o586 g u2 p u8
 have u21:=f fun p=>o53 g u9 a1 p
 have u22:=t fun p=>o274 g u11 a3 p
 have u23:=t fun p=>o1379 g u5 u6 p u14
 have u24:=f fun p=>o552 g u16 p a3
 have u25:=t fun p=>o645 g p u12 u17 u18
 have u26:=f fun p=>o1304 g p u3 u19 a5
 have u27:=t fun p=>o256 g p u20 u3
 have u28:=t fun p=>o750 g u21 p u0 u1
 have u29:=f fun p=>o222 g p u23 a5
 have u30:=t fun p=>o888 g u25 p a7 a8
 have u31:=t fun p=>o698 g u4 a7 p u26
 have u32:=t fun p=>o207 g u5 u27 p
 have u33:=t fun p=>o892 g u25 p a0 u29
 have u34:=f fun p=>o318 g u30 p u28
 have u35:=f fun p=>o550 g u32 p u8
 have u36:=t fun p=>o724 g u4 u34 p u24
 have u37:=f fun p=>r101 g p u33 a3 u15 u36 a1 a4 a5 u31 u30
 have u38:=t fun p=>o717 g u4 u37 p u29
 have u39:=f fun p=>o336 g p u38 u13
 have u40:=f fun p=>o497 g u38 u13 p
 have u41:=f fun p=>o504 g u38 p u22
 have u42:=t fun p=>o1390 g u3 u0 u40 p
 have u43:=f fun p=>o590 g u42 p a3
 have u44:=t fun p=>o270 g p u43 u10
 have u45:=t fun p=>o734 g a4 p a2 u43
 have u46:=t fun p=>o768 g a1 p u35 u43
 have u47:=t fun p=>o1380 g u5 u6 p u43
 have u48:=f fun p=>o227 g p u44 u41
 have u49:=f fun p=>o505 g p u47 u8
 have u50:=f fun p=>o1103 g p u46 a0 u48
 have u51:=f fun p=>o906 g p u45 u39 u49
 o891 g u25 u51 u50 u26
private lemma r103 (g:Ctx):F g 3 4 9→F g 2 3 4→F g 4 10 11→F g 1 4 10→T g 11 12 13→F g 1 2 4→F g 3 6 9→F g 5 7 11→F g 1 2 5→T g 0 1 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>o1451 g p
 have u9:=t fun p=>r96 g p a4
 have u10:=t fun p=>o707 g u4 a1 a0 p
 have u11:=f fun p=>o521 g p u6 u3
 have u12:=t fun p=>o1370 g u6 u3 p u5
 have u13:=f fun p=>o546 g u6 u7 p
 have u14:=t fun p=>o1376 g u6 u7 a7 p
 have u15:=f fun p=>o586 g u1 p u9
 have u16:=t fun p=>o1313 g u10 p u0 u5
 have u17:=t fun p=>o697 g u4 a1 p u11
 have u18:=t fun p=>o275 g u14 a4 p
 have u19:=t fun p=>o256 g p u15 u3
 have u20:=f fun p=>o308 g a9 p u16
 have u21:=f fun p=>o478 g u17 p u12
 have u22:=t fun p=>o274 g u18 a4 p
 have u23:=t fun p=>o207 g u6 u19 p
 have u24:=t fun p=>r102 g p u20 a2 a4 a5 a7 a6 a1 a0 a8
 have u25:=t fun p=>o94 g p u21 u8
 have u26:=f fun p=>o1304 g p u3 u21 a7
 have u27:=f fun p=>o550 g u23 p u9
 have u28:=f fun p=>o324 g p u24 u12
 have u29:=f fun p=>o454 g u24 u12 p
 have u30:=f fun p=>o464 g u24 p u22
 have u31:=t fun p=>o698 g u4 a1 p u26
 have u32:=f fun p=>o23 g p u25 u28
 have u33:=t fun p=>o1390 g u3 u0 u29 p
 have u34:=f fun p=>o590 g u33 p a4
 have u35:=t fun p=>o270 g p u34 u14
 have u36:=t fun p=>o768 g u20 p u27 u34
 have u37:=f fun p=>o1083 g p a3 a2 u34
 have u38:=t fun p=>o1380 g u6 u7 p u34
 have u39:=f fun p=>o227 g p u35 u30
 have u40:=t fun p=>o646 g p u37 u13 u2
 have u41:=f fun p=>o505 g p u38 u9
 have u42:=t fun p=>o1169 g u31 u36 p u39
 have u43:=t fun p=>o891 g u40 u32 p u26
 have u44:=f fun p=>o400 g p u42 u12
 o1102 g u43 u36 u44 u41
private lemma r104 (g:Ctx):F g 2 3 5→F g 4 6 9→F g 4 10 11→F g 1 4 10→F g 1 2 4→T g 11 12 13→F g 3 5 9→F g 5 7 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>r96 g p a5
 have u8:=t fun p=>o717 g u3 a0 p a7
 have u9:=t fun p=>o718 g u3 a0 a6 p
 have u10:=f fun p=>o133 g p u5 a6
 have u11:=t fun p=>o1370 g u5 u2 p u4
 have u12:=f fun p=>o546 g u5 u6 p
 have u13:=t fun p=>o206 g u5 u9 p
 have u14:=f fun p=>o955 g p u3 a0 u10
 have u15:=f fun p=>o336 g p u8 u11
 have u16:=f fun p=>o497 g u8 u11 p
 have u17:=f fun p=>o550 g u13 p u7
 have u18:=t fun p=>o1390 g u2 u0 u16 p
 have u19:=f fun p=>o590 g u18 p a5
 have u20:=t fun p=>o734 g a4 p a2 u19
 have u21:=t fun p=>o768 g u14 p u17 u19
 have u22:=f fun p=>o1083 g p a3 a2 u19
 have u23:=t fun p=>o1380 g u5 u6 p u19
 have u24:=t fun p=>o646 g p u22 u12 u1
 have u25:=f fun p=>o505 g p u23 u7
 have u26:=f fun p=>o906 g p u20 u15 u25
 have u27:=f fun p=>o1102 g p u21 a0 u25
 o891 g u24 u26 u27 a1
private lemma r105 (g:Ctx):T g 1 4 9→T g 0 1 4→F g 1 6 9→F g 1 2 5→F g 5 7 9→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o62 g p a2 a0
 have u4:=t fun p=>o973 g a0 a3 p a4
 have u5:=f fun p=>o453 g p u2 u0
 have u6:=t fun p=>o1370 g u2 u0 p u1
 have u7:=t fun p=>o858 g a1 u3 p u5
 o324 g u7 u4 u6
private lemma r106 (g:Ctx):T g 2 5 7→F g 3 4 6→F g 4 10 11→F g 4 6 9→F g 1 4 10→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>r96 g p a5
 have u8:=f fun p=>o1035 g p u3 a4 a2
 have u9:=f fun p=>o544 g u5 u3 p
 have u10:=t fun p=>o1370 g u5 u3 p u4
 have u11:=f fun p=>o1448 g u5 p
 have u12:=f fun p=>o546 g u5 u6 p
 have u13:=t fun p=>o1394 g u6 u0 u4 p
 have u14:=f fun p=>o586 g u1 p u7
 have u15:=f fun p=>o66 g p u5 u8
 have u16:=f fun p=>o324 g p a0 u10
 have u17:=f fun p=>o353 g p a0 u10
 have u18:=f fun p=>o454 g a0 u10 p
 have u19:=f fun p=>o52 g u17 u15 p
 have u20:=t fun p=>o1390 g u3 u0 u18 p
 have u21:=t fun p=>o743 g u19 p u9 u11
 have u22:=f fun p=>o590 g u20 p a5
 have u23:=t fun p=>o113 g p u14 u21
 have u24:=t fun p=>o776 g a4 a2 u22 p
 have u25:=f fun p=>o1069 g p a4 a2 u22
 have u26:=f fun p=>o1083 g p a4 a2 u22
 have u27:=t fun p=>o1380 g u5 u6 p u22
 have u28:=f fun p=>o596 g u13 u24 p
 have u29:=t fun p=>o646 g p u26 u12 u2
 have u30:=f fun p=>o468 g p u27 u7
 have u31:=t fun p=>o893 g u29 p a1 a3
 have u32:=f fun p=>o111 g p u23 u30
 have u33:=f fun p=>o907 g u31 p u16 u30
 have u34:=f fun p=>o1255 g p u33 a2 u22
 have u35:=t fun p=>o759 g p u34 u12 u2
 have u36:=f fun p=>o1292 g p u34 u12 u2
 have u37:=f fun p=>o883 g p u35 u16 u32
 o630 g u37 u25 u36 u28
private lemma r107 (g:Ctx):F g 3 6 9→T g 0 4 10→F g 5 7 11→F g 1 2 5→T g 11 12 13→T g 0 1 2→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=t fun p=>r22 g p
 have u8:=t fun p=>r96 g p a4
 have u9:=f fun p=>o579 g u2 p a4
 have u10:=f fun p=>o132 g p u4 a0
 have u11:=t fun p=>o208 g u4 u2 p
 have u12:=f fun p=>o544 g u4 u2 p
 have u13:=t fun p=>o1370 g u4 u2 p u3
 have u14:=f fun p=>o1448 g u4 p
 have u15:=f fun p=>o546 g u4 u5 p
 have u16:=t fun p=>o1394 g u5 u0 u3 p
 have u17:=f fun p=>o292 g a5 p u6
 have u18:=f fun p=>o345 g a1 p u8
 have u19:=t fun p=>o1379 g u4 u5 p u9
 have u20:=f fun p=>o552 g u11 p a4
 have u21:=f fun p=>r100 g p a0 a2 a4 a3 u18 a5
 have u22:=f fun p=>o222 g p u19 a2
 have u23:=t fun p=>o13 g p u21 a1
 have u24:=f fun p=>o1035 g p u2 u21 u18
 have u25:=t fun p=>o14 g p u21 u23
 have u26:=f fun p=>r105 g p u25 u24 a3 u22
 have u27:=t fun p=>o774 g u26 p u12 u14
 have u28:=t fun p=>o195 g p u18 u27
 have u29:=t fun p=>o1313 g u27 p u0 u3
 have u30:=t fun p=>o33 g a1 u28 p
 have u31:=f fun p=>r13 g p u8 a4 u30 a2
 have u32:=t fun p=>r104 g p u31 u18 u21 u17 a4 u10 u22
 have u33:=f fun p=>o400 g u32 p u13
 have u34:=f fun p=>o1190 g p u27 u33 a2
 have u35:=t fun p=>r103 g u34 p u18 u21 a4 u17 a0 a2 a3 u25
 have u36:=f fun p=>o390 g u35 p u29
 have u37:=f fun p=>r106 g p u36 u18 u31 u21 a4
 have u38:=f fun p=>o51 g a3 u37 p
 have u39:=f fun p=>o93 g u6 p u37
 have u40:=f fun p=>o966 g p a3 u37 u22
 have u41:=f fun p=>o1044 g p a3 u37 a2
 have u42:=t fun p=>o758 g u40 p u12 u14
 have u43:=t fun p=>o759 g u40 p u15 u1
 have u44:=t fun p=>o645 g p u41 u12 u14
 have u45:=t fun p=>o1215 g u42 p u39 a2
 have u46:=t fun p=>o1221 g u42 p u0 u3
 have u47:=t fun p=>o1253 g u43 u36 p u20
 have u48:=t fun p=>o7 g p u40 u44
 have u49:=f fun p=>o313 g p u35 u45
 have u50:=f fun p=>o389 g u35 u45 p
 have u51:=f fun p=>o959 g p u46 a3 u37
 have u52:=f fun p=>o1124 g p u47 u37 a2
 have u53:=f fun p=>o300 g u48 p u45
 have u54:=t fun p=>o889 g u44 u49 p a0
 have u55:=t fun p=>o891 g u44 p u52 u31
 have u56:=f fun p=>o1114 g u54 p u37 a2
 have u57:=t fun p=>o26 g u55 u6 p
 have u58:=f fun p=>o322 g u55 u6 p
 have u59:=t fun p=>o755 g u51 u56 u20 p
 have u60:=t fun p=>o756 g u51 u56 p u14
 have u61:=t fun p=>o1338 g u47 u60 u50 p
 have u62:=t fun p=>o1339 g u47 u60 u58 p
 have u63:=f fun p=>o578 g u61 p u7
 have u64:=f fun p=>o329 g u57 p u62
 have u65:=t fun p=>o1428 g u16 u59 p u63
 have u66:=f fun p=>o557 g u13 p u65
 have u67:=t fun p=>o742 g u38 u64 u66 p
 have u68:=f fun p=>o1093 g u35 p u64 u66
 have u69:=f fun p=>o590 g u67 p a4
 o749 g u53 u68 u18 u69
private lemma r108 (g:Ctx):T g 0 4 10→F g 1 2 5→F g 5 7 11→T g 11 12 13→T g 0 1 2→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r96 g p a3
 have u9:=t fun p=>r107 g p a0 a2 a1 a3 a4
 have u10:=f fun p=>o579 g u2 p a3
 have u11:=t fun p=>o1370 g u5 u2 p u4
 have u12:=f fun p=>o292 g a4 p u7
 have u13:=f fun p=>o345 g a0 p u8
 have u14:=f fun p=>o586 g u1 p u8
 have u15:=t fun p=>o1202 g u9 u2 p a2
 have u16:=t fun p=>o1379 g u5 u6 p u10
 have u17:=t fun p=>o1207 g u9 u2 p u14
 have u18:=f fun p=>o400 g p u15 u11
 have u19:=f fun p=>o497 g u15 u11 p
 have u20:=f fun p=>o222 g p u16 a2
 have u21:=t fun p=>o1390 g u2 u0 u19 p
 have u22:=f fun p=>o590 g u21 p a3
 have u23:=f fun p=>o1324 g p u6 u13 u22
 have u24:=t fun p=>o1380 g u5 u6 p u22
 have u25:=f fun p=>o505 g p u24 u8
 have u26:=f fun p=>o137 g p u17 u25
 have u27:=f fun p=>o996 g p u3 u18 u25
 r104 g u18 u23 u13 u27 u12 a3 u26 u20
private lemma r109 (g:Ctx):F g 2 3 5→F g 4 6 9→F g 1 2 4→T g 11 12 13→F g 5 7 9→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r96 g p a3
 have u9:=t fun p=>o717 g u3 a0 p a4
 have u10:=t fun p=>o208 g u5 u2 p
 have u11:=f fun p=>o453 g p u5 u2
 have u12:=f fun p=>o496 g p u5 u2
 have u13:=t fun p=>o1370 g u5 u2 p u4
 have u14:=f fun p=>o586 g u1 p u8
 have u15:=f fun p=>o552 g u10 p a3
 have u16:=f fun p=>o76 g a0 u11 p
 have u17:=t fun p=>o716 g u3 a0 u12 p
 have u18:=f fun p=>o955 g p u3 a0 u12
 have u19:=f fun p=>o497 g u9 u13 p
 have u20:=f fun p=>o499 g u9 u13 p
 have u21:=t fun p=>o724 g u3 u16 p u15
 have u22:=f fun p=>o550 g u17 p u8
 have u23:=t fun p=>o1390 g u2 u0 u19 p
 have u24:=t fun p=>o142 g u21 u2 p
 have u25:=f fun p=>o590 g u23 p a3
 have u26:=t fun p=>o152 g p u14 u24
 have u27:=t fun p=>o768 g u18 p u22 u25
 have u28:=t fun p=>o1380 g u5 u6 p u25
 have u29:=f fun p=>o505 g p u28 u8
 have u30:=f fun p=>o137 g p u26 u29
 have u31:=f fun p=>o996 g p u3 a0 u29
 have u32:=f fun p=>o1006 g p u3 a0 u29
 have u33:=f fun p=>o1102 g p u27 a0 u29
 have u34:=t fun p=>r104 g a0 a1 p u31 a2 a3 u30 a4
 have u35:=t fun p=>o643 g p u32 u14 u25
 have u36:=t fun p=>o1342 g u34 u8 p u20
 have u37:=t fun p=>o891 g u35 p u33 a1
 o322 g u37 u7 u36
private lemma r110 (g:Ctx):T g 0 1 9→T g 3 6 10→F g 5 7 10→F g 3 6 9→T g 2 3 4→T g 3 9 11→T g 10 11 13→T g 4 10 11→F g 4 6 9→F g 2 4 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1451 g p
 have u4:=t fun p=>o891 g a0 p a9 a8
 have u5:=t fun p=>o1370 g u2 u0 p u1
 have u6:=t fun p=>o26 g u4 u3 p
 have u7:=f fun p=>o322 g u4 u3 p
 have u8:=f fun p=>o216 g u5 p a2
 have u9:=t fun p=>o1219 g a5 p u7 u1
 have u10:=t fun p=>o1342 g a7 a6 u7 p
 have u11:=f fun p=>o314 g p a4 u9
 have u12:=f fun p=>o329 g u6 p u10
 have u13:=t fun p=>o889 g a0 u11 p a3
 o1097 g u13 a1 u12 u8
private lemma r111 (g:Ctx):T g 4 10 11→F g 10 11 12→F g 5 7 11→F g 1 2 4→F g 6 11 12→F g 1 2 5→F g 5 8 11→T g 10 11 13→F g 4 6 9→F g 3 5 7→False:=
 fun a0 a1 a2 a3 _a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=f fun p=>o451 g p a0 a7
 have u9:=f fun p=>o537 g a0 a7 p
 have u10:=f fun p=>o586 g u1 p a7
 have u11:=f fun p=>o1202 g p u3 a9 a2
 have u12:=f fun p=>o381 g p u6 u3
 have u13:=f fun p=>o544 g u6 u3 p
 have u14:=t fun p=>o1370 g u6 u3 p u5
 have u15:=f fun p=>o546 g u6 u7 p
 have u16:=t fun p=>o1380 g u6 u7 p a1
 have u17:=t fun p=>o256 g p u10 u3
 have u18:=f fun p=>o50 g a5 u12 p
 have u19:=f fun p=>o225 g p u16 a2
 have u20:=f fun p=>o233 g p u16 a6
 have u21:=f fun p=>o524 g p u16 a7
 have u22:=t fun p=>o207 g u6 u17 p
 have u23:=f fun p=>o550 g u22 p a7
 have u24:=t fun p=>o182 g p u23 a0
 have u25:=t fun p=>o741 g u18 p u23 a1
 have u26:=f fun p=>o1187 g p u24 a9 a2
 have u27:=f fun p=>o101 g p u25 u8
 have u28:=t fun p=>o698 g u4 p u26 a8
 have u29:=t fun p=>o729 g a3 u27 a8 p
 have u30:=f fun p=>o965 g p a3 u27 a8
 have u31:=t fun p=>o758 g u30 p u13 u9
 have u32:=t fun p=>o759 g u30 p u15 u2
 have u33:=t fun p=>o1258 g u32 p u23 a1
 have u34:=f fun p=>r110 g p u33 u19 u11 u28 u31 a7 a0 a8 u27
 have u35:=t fun p=>o643 g u34 p u10 a1
 have u36:=t fun p=>o1009 g u35 a3 p u21
 have u37:=t fun p=>o1012 g u35 a5 p u19
 have u38:=t fun p=>o1013 g u35 a5 p u20
 have u39:=f fun p=>o424 g u36 p u14
 have u40:=f fun p=>o456 g u37 u14 p
 have u41:=t fun p=>o1179 g u33 p u39 u19
 have u42:=t fun p=>o1401 g u29 u0 u40 p
 have u43:=f fun p=>o388 g u28 u41 p
 have u44:=f fun p=>o466 g u38 p u42
 o1341 g a0 a7 u43 u44
private lemma r112 (g:Ctx):F g 10 11 12→F g 4 6 9→T g 11 12 13→F g 1 2 5→F g 5 7 11→T g 0 1 2→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=t fun p=>o1443 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=t fun p=>r96 g p a2
 have u8:=f fun p=>r108 g p a3 a4 a2 a5
 have u9:=f fun p=>o579 g u2 p a2
 have u10:=f fun p=>o217 g a4 u3 p
 have u11:=t fun p=>o208 g u4 u2 p
 have u12:=t fun p=>o1370 g u4 u2 p u3
 have u13:=f fun p=>o546 g u4 u5 p
 have u14:=t fun p=>o1380 g u4 u5 p a0
 have u15:=f fun p=>o292 g a5 p u6
 have u16:=f fun p=>o586 g u0 p u7
 have u17:=t fun p=>o1379 g u4 u5 p u9
 have u18:=f fun p=>o552 g u11 p a2
 have u19:=f fun p=>o225 g p u14 a4
 have u20:=f fun p=>o468 g p u14 u7
 have u21:=t fun p=>o256 g p u16 u2
 have u22:=f fun p=>o222 g p u17 a4
 have u23:=t fun p=>o207 g u4 u21 p
 have u24:=f fun p=>o991 g p u21 a3 u20
 have u25:=t fun p=>r109 g p a1 u15 a2 u22
 have u26:=f fun p=>o550 g u23 p u7
 have u27:=f fun p=>o400 g u25 p u12
 have u28:=f fun p=>o1176 g p u21 u27 u19
 have u29:=f fun p=>r111 g p a0 a4 u15 u18 a3 u10 u7 a1 u27
 have u30:=t fun p=>o734 g u15 p u29 a0
 have u31:=f fun p=>r100 g p u28 a4 a2 a3 u29 a5
 have u32:=f fun p=>o27 g p u30 u8
 have u33:=t fun p=>o635 g p u31 u29 a0
 have u34:=f fun p=>o1083 g p u31 u29 a0
 have u35:=f fun p=>o28 g p u30 u32
 have u36:=f fun p=>r105 g p u33 u24 a3 u22
 have u37:=t fun p=>o646 g p u34 u13 u1
 have u38:=t fun p=>o775 g u36 p u13 u1
 have u39:=t fun p=>o891 g u37 u35 p a1
 have u40:=t fun p=>o1334 g u38 p u26 a0
 have u41:=t fun p=>o1103 g u39 u40 p u19
 have u42:=f fun p=>o1169 g p u40 u27 u19
 r106 g u41 u42 u29 a1 u31 a2
private lemma r113 (g:Ctx):F g 4 6 9→F g 1 2 5→T g 11 12 13→F g 5 7 11→T g 0 1 2→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=t fun p=>r112 g p a0 a2 a1 a3 a4
 have u8:=f fun p=>o579 g u2 p a2
 have u9:=t fun p=>o208 g u4 u2 p
 have u10:=f fun p=>o544 g u4 u2 p
 have u11:=t fun p=>o1370 g u4 u2 p u3
 have u12:=f fun p=>o1448 g u4 p
 have u13:=f fun p=>o546 g u4 u5 p
 have u14:=f fun p=>o292 g a4 p u6
 have u15:=f fun p=>o536 g p u7 a2
 have u16:=f fun p=>o581 g p u7 a2
 have u17:=f fun p=>o590 g p u7 a2
 have u18:=t fun p=>o1379 g u4 u5 p u8
 have u19:=f fun p=>o552 g u9 p a2
 have u20:=t fun p=>o1371 g u4 u2 p u16
 have u21:=t fun p=>o1390 g u2 u0 p u17
 have u22:=f fun p=>o222 g p u18 a3
 have u23:=f fun p=>o439 g u6 p u21
 have u24:=f fun p=>o454 g p u11 u21
 have u25:=f fun p=>o497 g p u11 u21
 have u26:=f fun p=>o522 g p u11 u21
 have u27:=f fun p=>o557 g u11 u21 p
 have u28:=f fun p=>o966 g p a1 u24 u22
 have u29:=f fun p=>o973 g p a1 u24 u22
 have u30:=f fun p=>o1044 g p a1 u24 a3
 have u31:=f fun p=>o1202 g p u2 u25 a3
 have u32:=t fun p=>o758 g u28 p u10 u12
 have u33:=t fun p=>o759 g u28 p u13 u1
 have u34:=t fun p=>o774 g u29 p u10 u12
 have u35:=t fun p=>o645 g p u30 u10 u12
 have u36:=f fun p=>r100 g p u31 a3 a2 a1 u15 a4
 have u37:=t fun p=>o1215 g u32 p u26 a3
 have u38:=t fun p=>o1219 g u32 p u23 u3
 have u39:=t fun p=>o1221 g u32 p u0 u3
 have u40:=f fun p=>o1190 g p u34 u25 a3
 have u41:=t fun p=>o1313 g u34 p u0 u3
 have u42:=t fun p=>o12 g p u29 u35
 have u43:=f fun p=>o959 g p u39 a1 u24
 have u44:=t fun p=>r103 g u40 p u15 u36 a2 u14 u31 a3 a1 u42
 r99 g u44 u20 u27 u19 u43 a3 u24 u31 u35 u33 u37 u38 u41
private lemma r114 (g:Ctx):T g 4 6 9→F g 5 7 11→T g 11 12 13→F g 1 2 4→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=t fun p=>r96 g p a2
 have u7:=t fun p=>o1304 g a0 u1 p a1
 have u8:=t fun p=>o1307 g a0 u1 p u2
 have u9:=f fun p=>o521 g p u3 u1
 have u10:=t fun p=>o1370 g u3 u1 p u2
 have u11:=f fun p=>o322 g p u5 u8
 have u12:=f fun p=>o439 g u5 u8 p
 have u13:=f fun p=>o441 g u5 u8 p
 have u14:=f fun p=>o424 g p u7 u10
 have u15:=t fun p=>o1390 g u1 u0 u12 p
 have u16:=f fun p=>o1397 g p u6 u0 u13
 have u17:=f fun p=>o862 g p u11 u14 u9
 have u18:=f fun p=>o590 g u15 p a2
 have u19:=t fun p=>o641 g u17 p u16 u18
 have u20:=t fun p=>o1380 g u3 u4 p u18
 have u21:=t fun p=>o1002 g u19 a3 u14 p
 o524 g u21 u20 u6
private lemma r115 (g:Ctx):T g 4 10 11→T g 1 9 10→F g 10 11 12→F g 1 2 4→F g 4 6 9→F g 6 10 12→T g 1 9 12→F g 5 7 11→F g 2 5 7→T g 10 11 13→F g 4 5 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=t fun p=>r22 g p
 have u8:=f fun p=>o1132 g p a0 a8 a7
 have u9:=f fun p=>o387 g a1 p a9
 have u10:=f fun p=>o493 g p a0 a9
 have u11:=t fun p=>o1341 g a0 a9 a10 p
 have u12:=t fun p=>o1370 g u4 u1 p u3
 have u13:=t fun p=>o1374 g u4 u5 p a5
 have u14:=t fun p=>o1376 g u4 u5 a7 p
 have u15:=t fun p=>o1380 g u4 u5 p a2
 have u16:=t fun p=>o1073 g a6 a3 u8 p
 have u17:=t fun p=>o1005 g a1 u2 p u10
 have u18:=f fun p=>o576 g u11 p u7
 have u19:=t fun p=>o220 g u12 u11 p
 have u20:=f fun p=>o550 g u13 p a9
 have u21:=f fun p=>o225 g p u15 a7
 have u22:=f fun p=>o570 g u19 p u7
 have u23:=t fun p=>o182 g p u20 a0
 have u24:=f fun p=>o216 g u12 p u21
 have u25:=f fun p=>o1124 g p u23 a8 a7
 have u26:=t fun p=>o729 g a3 u25 a4 p
 have u27:=t fun p=>o730 g a3 u25 a4 p
 have u28:=f fun p=>o965 g p a3 u25 a4
 have u29:=t fun p=>o1401 g u26 u0 p u18
 have u30:=t fun p=>o1409 g u26 u20 a2 p
 have u31:=t fun p=>o757 g u28 p u9 a2
 have u32:=f fun p=>o441 g u6 p u29
 have u33:=f fun p=>o584 g u14 u30 p
 have u34:=t fun p=>o1185 g u31 p u32 u24
 have u35:=t fun p=>o1417 g u27 a5 p u33
 have u36:=f fun p=>o396 g u17 u34 p
 o1344 g u16 u35 u36 u22
private lemma r116 (g:Ctx):F g 2 4 6→F g 4 10 11→F g 5 8 10→F g 10 11 12→F g 2 5 8→F g 4 6 9→F g 5 7 11→F g 3 5 7→F g 1 2 4→F g 6 11 12→False:=
 fun a0 a1 _a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=f fun p=>o965 g p a8 a0 a5
 have u7:=t fun p=>o731 g a8 a0 p a9
 have u8:=t fun p=>o1370 g u4 u1 p u3
 have u9:=f fun p=>o546 g u4 u5 p
 have u10:=t fun p=>o1380 g u4 u5 p a3
 have u11:=f fun p=>o1187 g p u7 a7 a6
 have u12:=f fun p=>o110 g p u8 a4
 have u13:=t fun p=>o759 g u6 p u9 u0
 have u14:=f fun p=>o225 g p u10 a6
 have u15:=t fun p=>o698 g u2 p u11 a5
 have u16:=t fun p=>o1255 g u13 p a1 a3
 o1091 g u15 u16 u12 u14
private lemma r117 (g:Ctx):F g 4 9 12→F g 10 11 12→F g 6 10 11→F g 2 5 8→F g 5 8 10→F g 2 5 7→F g 5 7 9→F g 3 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1444 g p
 have u1:=f fun p=>o1446 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1450 g p
 have u4:=f fun p=>o546 g u2 u3 p
 have u5:=f fun p=>o200 g a0 u4 p
 have u6:=t fun p=>o775 g p a0 u4 u0
 have u7:=t fun p=>o808 g p a0 u4 u0
 have u8:=f fun p=>o199 g u5 u4 p
 have u9:=t fun p=>o970 g u6 u1 p a7
 have u10:=f fun p=>o1088 g p u7 a5 a6
 have u11:=f fun p=>o1096 g u9 p a3 a4
 have u12:=t fun p=>o713 g u1 u10 p u8
 o1250 g u12 u11 a2 a1
private lemma r118 (g:Ctx):F g 10 11 12→F g 4 6 9→F g 1 2 4→F g 6 10 12→F g 5 7 11→F g 2 5 7→T g 10 11 13→F g 2 5 8→F g 3 5 7→F g 6 11 12→F g 5 8 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>o1451 g p
 have u9:=f fun p=>o586 g u1 p a6
 have u10:=f fun p=>o1202 g p u3 a8 a4
 have u11:=f fun p=>o247 g u0 u5 p
 have u12:=f fun p=>o544 g u6 u3 p
 have u13:=f fun p=>o1448 g u6 p
 have u14:=f fun p=>o546 g u6 u7 p
 have u15:=t fun p=>o1374 g u6 u7 p a3
 have u16:=t fun p=>o1380 g u6 u7 p a0
 have u17:=f fun p=>o93 g u8 p a5
 have u18:=t fun p=>o251 g u11 p u3
 have u19:=f fun p=>o550 g u15 p a6
 have u20:=f fun p=>o225 g p u16 a4
 have u21:=f fun p=>o233 g p u16 a10
 have u22:=f fun p=>o223 g p u18 a4
 have u23:=t fun p=>r117 g p a0 u19 a7 u21 a5 u22 u10
 have u24:=t fun p=>o1334 g u23 p u19 a0
 have u25:=f fun p=>o1103 g p u24 a5 u20
 have u26:=f fun p=>o1169 g p u24 a8 u20
 have u27:=f fun p=>o965 g p a2 u25 a1
 have u28:=t fun p=>r116 g u25 p u21 a0 a7 a1 a4 a8 a2 a9
 have u29:=t fun p=>o698 g u4 p u26 a1
 have u30:=t fun p=>o757 g u27 p u9 a0
 have u31:=t fun p=>o758 g u27 p u12 u13
 have u32:=t fun p=>o759 g u27 p u14 u2
 have u33:=t fun p=>o1182 g u30 p u17 u20
 have u34:=t fun p=>o1258 g u32 p u19 a0
 have u35:=f fun p=>o388 g u29 u33 p
 have u36:=f fun p=>r110 g p u34 u20 u10 u29 u31 a6 u28 a1 u25
 have u37:=t fun p=>o643 g u36 p u9 a0
 have u38:=t fun p=>o646 g u36 p u14 u2
 r115 g u28 u37 a0 a2 a1 a3 u38 a4 a5 a6 u35
private lemma r119 (g:Ctx):T g 12 14 15→F g 4 7 10→T g 11 12 13→T g 5 7 10→F g 3 4 11→T g 3 9 14→F g 8 10 13→T g 8 12 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1450 g p
 have u3:=t fun p=>o1432 g a7 a0 a6 p
 have u4:=t fun p=>o1394 g u2 u0 u1 p
 have u5:=f fun p=>o565 g a3 p u3
 have u6:=f fun p=>o596 g u4 p a0
 have u7:=f fun p=>o1343 g p a2 a1 u5
 o1281 g a5 a4 u7 u6
private lemma r120 (g:Ctx):F g 2 4 6→T g 1 9 12→F g 1 2 4→F g 2 5 10→F g 4 5 10→T g 11 12 13→F g 8 10 13→T g 5 7 10→T g 2 3 4→F g 4 7 8→F g 5 7 11→F g 2 5 7→False:=
 fun a0 a1 a2 a3 _a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>r22 g p
 have u7:=f fun p=>r114 g p a10 a5 a2
 have u8:=f fun p=>o1112 g a8 p a11 a10
 have u9:=t fun p=>o208 g u4 u1 p
 have u10:=f fun p=>o544 g u4 u1 p
 have u11:=t fun p=>o1370 g u4 u1 p u3
 have u12:=f fun p=>o1448 g u4 p
 have u13:=t fun p=>o1394 g u5 u0 u3 p
 have u14:=f fun p=>o100 g a0 u7 p
 have u15:=t fun p=>o729 g a2 a0 u7 p
 have u16:=t fun p=>o730 g a2 a0 u7 p
 have u17:=f fun p=>o965 g p a2 a0 u7
 have u18:=f fun p=>o552 g u9 p a5
 have u19:=t fun p=>o833 g a9 u3 p u12
 have u20:=f fun p=>o548 g u4 u15 p
 have u21:=t fun p=>o758 g u17 p u10 u12
 have u22:=t fun p=>o280 g u19 a5 p
 have u23:=t fun p=>o733 g a2 u14 p u20
 have u24:=f fun p=>o1118 g p u21 a11 a10
 have u25:=t fun p=>o1219 g u21 p a9 u3
 have u26:=f fun p=>o558 g u11 p u22
 have u27:=t fun p=>o727 g u2 u24 p u20
 have u28:=f fun p=>o394 g a8 u25 p
 have u29:=t fun p=>o1354 g u23 a9 u26 p
 have u30:=t fun p=>o1282 g u27 u8 p u12
 have u31:=f fun p=>r119 g p u28 a5 a7 u8 u27 a6 u29
 have u32:=t fun p=>o1418 g u16 u18 p u31
 have u33:=t fun p=>o1428 g u13 u32 a6 p
 have u34:=f fun p=>o564 g a7 p u33
 have u35:=f fun p=>o578 g p u33 u6
 have u36:=f fun p=>o1343 g p a5 u28 u34
 have u37:=f fun p=>o1160 g p u30 a3 u35
 o1074 g a1 a2 u37 u36
private lemma r121 (g:Ctx):F g 0 1 9→T g 2 3 4→F g 8 10 13→F g 5 7 11→F g 2 5 7→F g 1 2 4→T g 11 12 13→T g 5 7 10→F g 2 5 10→F g 4 7 8→F g 1 2 6→F g 4 10 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>r22 g p
 have u7:=f fun p=>o579 g u2 p a6
 have u8:=t fun p=>o208 g u4 u2 p
 have u9:=f fun p=>o544 g u4 u2 p
 have u10:=f fun p=>o1448 g u4 p
 have u11:=f fun p=>o546 g u4 u5 p
 have u12:=t fun p=>o1394 g u5 u0 u3 p
 have u13:=t fun p=>o1379 g u4 u5 p u7
 have u14:=f fun p=>o552 g u8 p a6
 have u15:=t fun p=>o645 g a0 p u9 u10
 have u16:=t fun p=>o646 g a0 p u11 u1
 have u17:=f fun p=>o222 g p u13 a3
 have u18:=t fun p=>o1043 g u15 a5 p a11
 have u19:=t fun p=>o1075 g u16 a10 p u14
 have u20:=f fun p=>o1088 g a1 p a4 u17
 have u21:=f fun p=>o97 g u18 p a8
 have u22:=t fun p=>o807 g u20 p u9 u10
 have u23:=t fun p=>r120 g p u16 a5 a8 u21 a6 a2 a7 a1 a9 a3 a4
 have u24:=t fun p=>o1313 g u22 p u0 u3
 have u25:=f fun p=>o1124 g u23 p a4 a3
 have u26:=f fun p=>o390 g a1 p u24
 have u27:=t fun p=>o801 g u26 u25 u14 p
 have u28:=t fun p=>o802 g u26 u25 p u10
 have u29:=t fun p=>o1428 g u12 u27 a2 p
 have u30:=t fun p=>o1163 g u19 u28 a8 p
 o578 g u30 u29 u6
private lemma r122 (g:Ctx):F g 1 3 9→T g 2 3 4→F g 6 11 12→F g 8 10 13→F g 5 7 11→F g 2 5 7→F g 3 6 9→T g 5 7 10→T g 0 1 9→F g 4 7 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>o1112 g a1 p a5 a4
 have u8:=t fun p=>o7 g p a0 a8
 have u9:=f fun p=>o544 g u4 u2 p
 have u10:=f fun p=>o1448 g u4 p
 have u11:=f fun p=>o546 g u4 u5 p
 have u12:=f fun p=>o93 g u6 p a5
 have u13:=t fun p=>o758 g a0 p u9 u10
 have u14:=t fun p=>o759 g a0 p u11 u1
 have u15:=t fun p=>o130 g u7 p u13
 have u16:=t fun p=>o1215 g u13 p u12 a4
 have u17:=t fun p=>o1219 g u13 p a9 u3
 have u18:=t fun p=>o1221 g u13 p u0 u3
 have u19:=t fun p=>o1313 g u15 p u0 u3
 have u20:=f fun p=>o305 g u8 p u18
 r99 g a1 a7 a3 a2 u20 a4 a5 a6 a8 u14 u16 u17 u19
private lemma r123 (g:Ctx):T g 2 3 4→F g 5 7 11→F g 2 5 7→F g 1 2 4→F g 0 5 7→F g 8 10 13→T g 5 7 10→F g 4 7 8→T g 11 12 13→F g 2 5 10→F g 1 2 6→F g 4 10 11→F g 1 5 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 _a12=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r114 g p a1 a8 a3
 have u8:=t fun p=>r121 g p a0 a5 a1 a2 a3 a8 a6 a9 a7 a10 a11
 have u9:=f fun p=>o579 g u2 p a8
 have u10:=t fun p=>o208 g u4 u2 p
 have u11:=f fun p=>o544 g u4 u2 p
 have u12:=f fun p=>o1448 g u4 p
 have u13:=f fun p=>o546 g u4 u5 p
 have u14:=t fun p=>o72 g a0 u6 p
 have u15:=f fun p=>o930 g u8 p a4 a1
 have u16:=t fun p=>o1379 g u4 u5 p u9
 have u17:=f fun p=>o552 g u10 p a8
 have u18:=f fun p=>o79 g u14 p a2
 have u19:=f fun p=>o222 g p u16 a1
 have u20:=f fun p=>o1202 g p u2 u18 a1
 have u21:=f fun p=>o1088 g a0 p a2 u19
 have u22:=t fun p=>r122 g p a0 u17 a5 a1 a2 u20 a6 u8 a7
 have u23:=t fun p=>o807 g u21 p u11 u12
 have u24:=f fun p=>o884 g p u22 a4 u19
 have u25:=t fun p=>o965 g u22 a3 p u7
 have u26:=f fun p=>o1085 g u22 p u15 u11
 have u27:=f fun p=>o932 g p u23 a4 a1
 have u28:=t fun p=>o1313 g u23 p u0 u3
 have u29:=f fun p=>o1124 g u25 p a2 a1
 have u30:=f fun p=>o155 g u26 u13 p
 have u31:=t fun p=>o11 g p u27 u8
 have u32:=t fun p=>o629 g u24 p u30 u1
 have u33:=f fun p=>o308 g u31 p u28
 o1068 g u32 u33 u29 u17
private lemma r124 (g:Ctx):T g 1 3 9→F g 2 3 4→F g 12 13 15→F g 1 5 7→F g 5 7 11→F g 1 3 4→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1446 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1450 g p
 have u4:=f fun p=>o1027 g a0 p a3 a4
 have u5:=t fun p=>o56 g a5 p a0
 have u6:=f fun p=>o543 g u2 u0 p
 have u7:=f fun p=>o544 g u2 u0 p
 have u8:=f fun p=>o1448 g u2 p
 have u9:=f fun p=>o546 g u2 u3 p
 have u10:=f fun p=>o1234 g u5 p u4 u6
 have u11:=f fun p=>o1273 g p u4 u7 u8
 have u12:=f fun p=>o1369 g p u10 u9 a2
 o715 g u1 a1 u11 u12
private lemma r125 (g:Ctx):F g 4 9 11→F g 1 3 6→F g 6 11 12→F g 5 7 11→F g 2 5 7→F g 0 5 7→F g 3 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=f fun p=>o247 g u0 u4 p
 have u8:=f fun p=>o544 g u5 u2 p
 have u9:=f fun p=>o1448 g u5 p
 have u10:=f fun p=>o546 g u5 u6 p
 have u11:=t fun p=>o251 g u7 p u2
 have u12:=f fun p=>o198 g a0 u8 p
 have u13:=t fun p=>o774 g p a0 u8 u9
 have u14:=f fun p=>o223 g p u11 a3
 have u15:=f fun p=>o199 g u12 u10 p
 have u16:=t fun p=>o970 g u13 u3 p a6
 have u17:=f fun p=>o886 g p u13 a5 u14
 have u18:=f fun p=>o1114 g u16 p a4 a3
 have u19:=t fun p=>o637 g u17 p u15 u1
 o1070 g u19 a1 u18 a2
private lemma r126 (g:Ctx):T g 0 1 9→F g 5 7 11→F g 1 2 4→T g 11 12 13→T g 0 2 5→F g 2 3 4→F g 1 5 7→F g 2 5 7→F g 0 5 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=f fun p=>r114 g p a1 a3 a2
 have u9:=f fun p=>o36 g a2 a5 p
 have u10:=t fun p=>o894 g a0 a8 p u1
 have u11:=f fun p=>o579 g u3 p a3
 have u12:=t fun p=>o208 g u6 u3 p
 have u13:=f fun p=>o544 g u6 u3 p
 have u14:=f fun p=>o1448 g u6 p
 have u15:=f fun p=>o546 g u6 u7 p
 have u16:=t fun p=>o1376 g u6 u7 a1 p
 have u17:=t fun p=>o698 g u4 a5 p u8
 have u18:=t fun p=>o1379 g u6 u7 p u11
 have u19:=f fun p=>o552 g u12 p a3
 have u20:=f fun p=>o583 g u16 a3 p
 have u21:=f fun p=>o222 g p u18 a1
 have u22:=f fun p=>r124 g p a5 u20 a6 a1 u9
 have u23:=t fun p=>r109 g p u8 a2 a3 u21
 have u24:=t fun p=>o7 g p u22 a0
 have u25:=t fun p=>o758 g u22 p u13 u14
 have u26:=f fun p=>o400 g u23 p u10
 have u27:=t fun p=>o1221 g u25 p u0 u5
 have u28:=f fun p=>o1202 g p u3 u26 a1
 have u29:=f fun p=>o305 g u24 p u27
 have u30:=t fun p=>r125 g p u29 u19 a1 a7 a8 u28
 have u31:=f fun p=>o932 g p u30 a8 a1
 have u32:=f fun p=>o1190 g p u30 u26 a1
 have u33:=t fun p=>o1313 g u30 p u0 u5
 have u34:=t fun p=>o11 g p u31 a0
 have u35:=t fun p=>o691 g u31 p u15 u2
 have u36:=t fun p=>o888 g a0 p a5 u32
 have u37:=f fun p=>o308 g u34 p u33
 have u38:=f fun p=>o318 g u36 p u27
 have u39:=f fun p=>r101 g u23 a4 a3 u35 p u37 a2 a1 u17 u36
 o724 g u4 u38 u39 u19
private lemma r127 (g:Ctx):T g 4 9 14→F g 8 10 13→F g 2 5 10→T g 2 6 11→F g 6 11 12→F g 4 6 11→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1450 g p
 have u4:=t fun p=>r22 g p
 have u5:=t fun p=>o1352 g a0 a5 a4 p
 have u6:=f fun p=>o1448 g u2 p
 have u7:=t fun p=>o1394 g u3 u0 u1 p
 have u8:=t fun p=>o1353 g a0 a5 p u6
 have u9:=t fun p=>o1428 g u7 u5 a1 p
 have u10:=t fun p=>o1163 g a3 u8 a2 p
 o578 g u10 u9 u4
private lemma r128 (g:Ctx):F g 5 7 11→T g 0 1 2→T g 11 12 13→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>o1451 g p
 have u9:=t fun p=>r22 g p
 have u10:=t fun p=>r96 g p a2
 have u11:=f fun p=>o579 g u3 p a2
 have u12:=f fun p=>o217 g a0 u5 p
 have u13:=t fun p=>o208 g u6 u3 p
 have u14:=f fun p=>o544 g u6 u3 p
 have u15:=t fun p=>o1370 g u6 u3 p u5
 have u16:=f fun p=>o1448 g u6 p
 have u17:=f fun p=>o546 g u6 u7 p
 have u18:=t fun p=>o1376 g u6 u7 a0 p
 have u19:=t fun p=>o1394 g u7 u0 u5 p
 have u20:=f fun p=>o292 g a1 p u8
 have u21:=t fun p=>o283 g u10 a2 p
 have u22:=f fun p=>o586 g u1 p u10
 have u23:=t fun p=>o1379 g u6 u7 p u11
 have u24:=f fun p=>o552 g u13 p a2
 have u25:=t fun p=>o841 g u0 u5 p u16
 have u26:=f fun p=>o517 g p u18 a2
 have u27:=f fun p=>o583 g u18 a2 p
 have u28:=f fun p=>r114 g p a0 a2 u20
 have u29:=t fun p=>o256 g p u22 u3
 have u30:=f fun p=>o222 g p u23 a0
 have u31:=t fun p=>o280 g u25 a2 p
 have u32:=t fun p=>r113 g u28 p a2 a0 a1
 have u33:=t fun p=>o207 g u6 u29 p
 have u34:=t fun p=>r109 g p u28 u20 a2 u30
 have u35:=f fun p=>o558 g u15 p u31
 have u36:=t fun p=>o4 g a1 u32 p
 have u37:=f fun p=>o294 g a1 u32 p
 have u38:=f fun p=>o295 g a1 u32 p
 have u39:=f fun p=>o296 g a1 u32 p
 have u40:=f fun p=>o551 g u33 p u21
 have u41:=f fun p=>o400 g u34 p u15
 have u42:=t fun p=>o3 g u36 u32 p
 have u43:=f fun p=>o310 g u36 p u15
 have u44:=f fun p=>o1202 g p u3 u41 a0
 have u45:=t fun p=>r118 g p u28 u20 u40 a0 u37 u10 u38 u41 u24 u12
 have u46:=f fun p=>o536 g p u45 a2
 have u47:=f fun p=>o581 g p u45 a2
 have u48:=f fun p=>o590 g p u45 a2
 have u49:=t fun p=>o1371 g u6 u3 p u47
 have u50:=t fun p=>o1390 g u3 u0 p u48
 have u51:=f fun p=>o347 g p u15 u50
 have u52:=f fun p=>o439 g u8 p u50
 have u53:=f fun p=>o557 g u15 u50 p
 have u54:=f fun p=>o881 g a1 p u51 u30
 have u55:=t fun p=>o743 g u54 p u14 u16
 have u56:=t fun p=>o1138 g u55 p u0 u5
 have u57:=f fun p=>o297 g a1 p u56
 have u58:=f fun p=>r123 g p a0 u37 u20 u51 u53 u49 u52 a2 u39 u57 u46 u43
 have u59:=t fun p=>o698 g u4 u58 p u28
 have u60:=f fun p=>r126 g p a0 u20 a2 u42 u58 u43 u37 u51
 have u61:=f fun p=>o1187 g u59 p u41 a0
 have u62:=t fun p=>o645 g u60 p u14 u16
 have u63:=t fun p=>o646 g u60 p u17 u2
 have u64:=t fun p=>o1039 g u62 u4 p u26
 have u65:=t fun p=>o1075 g u63 u57 p u24
 have u66:=f fun p=>o413 g u64 p u50
 have u67:=f fun p=>r127 g p u53 u39 u65 u24 u61
 have u68:=t fun p=>o709 g u4 u58 p u67
 have u69:=f fun p=>o1190 g u68 p u41 a0
 have u70:=f fun p=>o1231 g u68 p u66 u35
 have u71:=t fun p=>r125 g u69 p u24 a0 u37 u51 u44
 have u72:=f fun p=>o1369 g p u70 u17 u27
 have u73:=f fun p=>o1022 g u71 p u43 a0
 have u74:=t fun p=>o715 g u4 u58 p u72
 have u75:=t fun p=>o1270 g u74 u73 u24 p
 have u76:=t fun p=>o1271 g u74 u73 p u16
 have u77:=t fun p=>o1428 g u19 u75 u53 p
 have u78:=t fun p=>o1163 g u65 u76 u39 p
 o578 g u78 u77 u9
private lemma r129 (g:Ctx):T g 2 6 11→F g 2 5 10→F g 8 10 13→F g 3 6 11→F g 6 11 12→F g 2 3 4→F g 12 13 15→F g 3 7 8→F g 7 8 12→F g 4 6 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 _a7 _a8 a9=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1446 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>r22 g p
 have u6:=t fun p=>o87 g p a3 a0
 have u7:=f fun p=>r127 g p a2 a1 a0 a4 a9
 have u8:=t fun p=>o724 g u1 p a3 a4
 have u9:=f fun p=>o1448 g u3 p
 have u10:=f fun p=>o546 g u3 u4 p
 have u11:=t fun p=>o1394 g u4 u0 u2 p
 have u12:=t fun p=>o75 g a5 p u6
 have u13:=t fun p=>o709 g u1 a5 p u7
 have u14:=t fun p=>o1211 g u12 p u0 u2
 have u15:=f fun p=>o1230 g u13 p a3 a4
 have u16:=f fun p=>o318 g p u8 u14
 have u17:=f fun p=>o1369 g p u15 u10 a6
 have u18:=t fun p=>o655 g u16 a5 p u17
 have u19:=t fun p=>o1270 g u18 a3 a4 p
 have u20:=t fun p=>o1271 g u18 a3 p u9
 have u21:=t fun p=>o1428 g u11 u19 a2 p
 have u22:=t fun p=>o1163 g a0 u20 a1 p
 o578 g u22 u21 u5
private lemma r130 (g:Ctx):F g 8 10 13→F g 2 3 4→T g 1 3 6→F g 6 11 12→F g 12 13 15→F g 7 8 12→F g 5 8 11→T g 0 1 2→F g 2 5 7→F g 7 11 12→F g 4 8 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>o843 g u0 a5 p a4
 have u9:=t fun p=>o953 g a2 u3 a1 p
 have u10:=f fun p=>o381 g p u5 u2
 have u11:=f fun p=>o546 g u5 u6 p
 have u12:=f fun p=>o278 g p u8 a0
 have u13:=t fun p=>o57 g p u10 a2
 have u14:=t fun p=>o1377 g u5 u6 p u12
 have u15:=t fun p=>o1393 g u6 u0 p u12
 have u16:=f fun p=>o366 g u13 p u14
 have u17:=f fun p=>o439 g u7 p u15
 have u18:=f fun p=>o1188 g u9 p u16 a6
 have u19:=f fun p=>o188 g u17 a10 p
 have u20:=f fun p=>o191 g u19 a9 p
 have u21:=t fun p=>o712 g u3 a1 p u20
 have u22:=t fun p=>o1211 g u21 p u0 u4
 have u23:=t fun p=>o58 g a2 u22 p
 have u24:=f fun p=>o305 g p a2 u22
 have u25:=t fun p=>o958 g a2 u22 u3 p
 have u26:=t fun p=>o959 g a2 u22 p a8
 have u27:=f fun p=>o371 g u23 p u15
 have u28:=t fun p=>o83 g u25 u22 p
 have u29:=t fun p=>o4 g a7 u26 p
 have u30:=f fun p=>o296 g a7 u26 p
 have u31:=f fun p=>o297 g a7 p u28
 have u32:=f fun p=>o311 g u29 p u14
 have u33:=f fun p=>o1023 g a2 p u32 a6
 have u34:=f fun p=>r129 g p u30 a0 u33 a3 a1 a4 u27 a5 u18
 have u35:=f fun p=>o1067 g p u31 u34 a3
 have u36:=f fun p=>o1075 g p u31 u34 a3
 have u37:=f fun p=>o8 g u24 u35 p
 have u38:=t fun p=>o629 g u24 u35 p u1
 have u39:=t fun p=>o646 g p u36 u11 u1
 have u40:=f fun p=>o17 g u37 u36 p
 have u41:=t fun p=>o155 g p u11 u38
 have u42:=t fun p=>o6 g u24 p u39
 o951 g u42 u41 u40 u11
private lemma r131 (g:Ctx):F g 2 3 4→F g 2 5 7→T g 0 1 2→T g 11 12 13→T g 1 3 6→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1442 g p
 have u2:=t fun p=>o1443 g p
 have u3:=f fun p=>o1444 g p
 have u4:=t fun p=>o1445 g p
 have u5:=f fun p=>o1446 g p
 have u6:=f fun p=>o1447 g p
 have u7:=t fun p=>o1449 g p
 have u8:=t fun p=>o1450 g p
 have u9:=t fun p=>r96 g p a3
 have u10:=t fun p=>r128 g p a2 a3
 have u11:=t fun p=>o953 g a4 u5 a0 p
 have u12:=t fun p=>o208 g u7 u4 p
 have u13:=f fun p=>o381 g p u7 u4
 have u14:=t fun p=>o1370 g u7 u4 p u6
 have u15:=f fun p=>o1448 g u7 p
 have u16:=f fun p=>o546 g u7 u8 p
 have u17:=t fun p=>o1394 g u8 u0 u6 p
 have u18:=f fun p=>o586 g u2 p u9
 have u19:=f fun p=>o566 g u10 p a3
 have u20:=f fun p=>o552 g u12 p a3
 have u21:=t fun p=>o57 g p u13 a4
 have u22:=t fun p=>o201 g u1 u14 p
 have u23:=t fun p=>o841 g u0 u6 p u15
 have u24:=f fun p=>o533 g p u17 a3
 have u25:=f fun p=>o574 g p u17 a3
 have u26:=f fun p=>o595 g u17 a3 p
 have u27:=t fun p=>o256 g p u18 u4
 have u28:=f fun p=>o267 g u6 u19 p
 have u29:=f fun p=>o365 g u21 p u14
 have u30:=t fun p=>o280 g u23 a3 p
 have u31:=t fun p=>o705 g u5 a0 p u24
 have u32:=t fun p=>o207 g u7 u27 p
 have u33:=f fun p=>o490 g u31 p u30
 have u34:=f fun p=>o550 g u32 p u9
 have u35:=t fun p=>r130 g p a0 a4 u20 u26 u28 u25 a2 a1 u19 u33
 have u36:=f fun p=>o539 g u22 p u35
 have u37:=f fun p=>o557 g u14 p u35
 have u38:=f fun p=>o244 g u0 u36 p
 have u39:=t fun p=>o1390 g u4 u0 u37 p
 have u40:=f fun p=>o590 g u39 p a3
 have u41:=t fun p=>o1396 g u8 u38 p u40
 have u42:=t fun p=>o273 g u41 u9 p
 have u43:=f fun p=>o562 g p u41 u9
 have u44:=t fun p=>o272 g u42 u9 p
 have u45:=f fun p=>o1169 g u11 p u29 u43
 have u46:=f fun p=>o384 g p u10 u44
 have u47:=f fun p=>o1334 g p u45 u34 u40
 have u48:=f fun p=>o985 g a4 p u46 u43
 have u49:=f fun p=>o1360 g p u47 u16 u3
 have u50:=f fun p=>o1250 g p u48 u34 u40
 o714 g u5 a0 u50 u49
private lemma r132 (g:Ctx):T g 8 10 13→F g 2 5 7→F g 1 2 4→T g 1 3 6→T g 5 7 11→T g 2 3 4→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r96 g p a6
 have u9:=t fun p=>o218 g p u4 a4
 have u10:=f fun p=>o546 g u5 u6 p
 have u11:=f fun p=>o93 g u7 p a1
 have u12:=f fun p=>o586 g u1 p u8
 have u13:=f fun p=>o557 g u9 p a0
 have u14:=t fun p=>o256 g p u12 u3
 have u15:=t fun p=>o1373 g u5 u3 p u12
 have u16:=f fun p=>o245 g u0 u13 p
 have u17:=t fun p=>o1390 g u3 u0 u13 p
 have u18:=t fun p=>o207 g u5 u14 p
 have u19:=f fun p=>o590 g u17 p a6
 have u20:=f fun p=>o550 g u18 p u8
 have u21:=t fun p=>o1396 g u6 u16 p u19
 have u22:=t fun p=>o273 g u21 u8 p
 have u23:=f fun p=>o562 g p u21 u8
 have u24:=t fun p=>o272 g u22 u8 p
 have u25:=f fun p=>o221 g p u15 u23
 have u26:=f fun p=>o1301 g p u14 u11 u23
 have u27:=f fun p=>o384 g p a4 u24
 have u28:=f fun p=>o1088 g a5 p a1 u25
 have u29:=f fun p=>o985 g a3 p u27 u23
 have u30:=t fun p=>o808 g u28 p u10 u2
 have u31:=f fun p=>o1258 g p u29 u20 u19
 have u32:=t fun p=>o1334 g u30 p u20 u19
 have u33:=t fun p=>o759 g p u31 u10 u2
 have u34:=f fun p=>o1103 g p u32 a1 u23
 o965 g u33 a2 u34 u26
private lemma r133 (g:Ctx):T g 6 11 13→F g 5 10 13→F g 5 8 11→F g 1 2 4→F g 4 6 9→T g 1 3 4→T g 4 6 11→F g 4 5 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=t fun p=>o1445 g p
 have u1:=t fun p=>o1449 g p
 have u2:=f fun p=>o438 g p a6 a0
 have u3:=f fun p=>o531 g a6 a0 p
 have u4:=t fun p=>o1338 g a6 a0 p a1
 have u5:=f fun p=>o544 g u1 u0 p
 have u6:=f fun p=>o965 g p a3 u2 a4
 have u7:=f fun p=>o361 g a5 p u4
 have u8:=t fun p=>o758 g u6 p u5 u3
 o1216 g u8 u7 a7 a2
private lemma r134 (g:Ctx):F g 1 3 9→F g 6 11 13→T g 2 3 6→F g 5 10 13→T g 11 12 13→T g 4 6 11→F g 2 5 7→T g 0 1 2→T g 1 3 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=t fun p=>r96 g p a4
 have u7:=t fun p=>r128 g p a7 a4
 have u8:=t fun p=>r131 g p a6 a7 a4 a8
 have u9:=t fun p=>o208 g u3 u1 p
 have u10:=f fun p=>o544 g u3 u1 p
 have u11:=f fun p=>o1448 g u3 p
 have u12:=t fun p=>o1394 g u4 u0 u2 p
 have u13:=f fun p=>o93 g u5 p a6
 have u14:=f fun p=>o292 g a7 p u5
 have u15:=f fun p=>o239 g p u6 a3
 have u16:=t fun p=>o758 g a0 p u10 u11
 have u17:=t fun p=>o841 g u0 u2 p u11
 have u18:=f fun p=>o574 g p u12 a4
 have u19:=f fun p=>r132 g p a6 u14 a8 u7 u8 a4
 have u20:=f fun p=>o212 g u9 p u15
 have u21:=t fun p=>o1221 g u16 p u0 u2
 have u22:=f fun p=>o277 g p u17 u19
 have u23:=t fun p=>o183 g p u20 a5
 have u24:=f fun p=>o305 g p a8 u21
 have u25:=f fun p=>o369 g a8 u21 p
 have u26:=t fun p=>o959 g a8 u21 p a6
 have u27:=t fun p=>o960 g a8 u21 p u13
 have u28:=t fun p=>o1372 g u3 u1 p u22
 have u29:=f fun p=>o295 g a7 u26 p
 have u30:=f fun p=>r17 g p u25 a4 u26 u6 a5 u23 a6
 have u31:=f fun p=>o376 g u27 p u28
 have u32:=f fun p=>o1115 g a2 p u29 u18
 have u33:=f fun p=>o1305 g p u1 u31 u18
 have u34:=f fun p=>o1285 g p u32 a1 u11
 have u35:=t fun p=>o729 g u14 u30 u33 p
 have u36:=t fun p=>o627 g u24 a0 u34 p
 o548 g u3 u35 u36
private lemma r135 (g:Ctx):F g 2 4 6→T g 2 3 6→T g 11 12 13→F g 2 5 7→T g 0 1 2→T g 1 3 6→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=t fun p=>r22 g p
 have u7:=t fun p=>o68 g p a0 a1
 have u8:=f fun p=>o70 g a1 p a0
 have u9:=t fun p=>r128 g p a4 a2
 have u10:=f fun p=>o247 g u0 u2 p
 have u11:=t fun p=>o208 g u3 u1 p
 have u12:=f fun p=>o1448 g u3 p
 have u13:=t fun p=>o1394 g u4 u0 u2 p
 have u14:=t fun p=>o92 g p a3 u5
 have u15:=f fun p=>o292 g a4 p u5
 have u16:=t fun p=>o54 g p u8 a5
 have u17:=f fun p=>o566 g u9 p a2
 have u18:=f fun p=>o552 g u11 p a2
 have u19:=t fun p=>o841 g u0 u2 p u12
 have u20:=f fun p=>o574 g p u13 a2
 have u21:=f fun p=>r132 g p a3 u15 a5 u9 u7 a2
 have u22:=t fun p=>o731 g u15 a0 p u18
 have u23:=f fun p=>o277 g p u19 u21
 have u24:=t fun p=>o1372 g u3 u1 p u23
 have u25:=f fun p=>o425 g u14 p u24
 have u26:=f fun p=>o1305 g p u1 u25 u20
 have u27:=t fun p=>o729 g u15 a0 u26 p
 have u28:=f fun p=>o965 g p u15 a0 u26
 have u29:=t fun p=>o1404 g u27 u10 u17 p
 have u30:=t fun p=>o1428 g u13 u29 u21 p
 have u31:=f fun p=>o578 g p u30 u6
 have u32:=f fun p=>r133 g p u31 u20 u15 u26 u16 u22 u25
 r134 g u28 u32 a1 u31 a2 u22 a3 a4 a5
private lemma r136 (g:Ctx):F g 1 3 9→T g 2 4 6→T g 11 12 13→F g 6 7 10→F g 2 5 7→T g 1 3 6→F g 3 4 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>r96 g p a2
 have u8:=t fun p=>o208 g u5 u3 p
 have u9:=f fun p=>o544 g u5 u3 p
 have u10:=f fun p=>o1448 g u5 p
 have u11:=f fun p=>o546 g u5 u6 p
 have u12:=f fun p=>o586 g u1 p u7
 have u13:=f fun p=>o552 g u8 p a2
 have u14:=t fun p=>o758 g a0 p u9 u10
 have u15:=t fun p=>o759 g a0 p u11 u2
 have u16:=t fun p=>o256 g p u12 u3
 have u17:=t fun p=>o1221 g u14 p u0 u4
 have u18:=t fun p=>o1253 g u15 a6 p u13
 have u19:=t fun p=>o207 g u5 u16 p
 have u20:=t fun p=>o959 g a5 u17 p a4
 have u21:=f fun p=>o550 g u19 p u7
 have u22:=f fun p=>r17 g a1 a3 a2 u20 u7 u18 p a4
 o183 g u22 u21 u18
private lemma r137 (g:Ctx):T g 4 6 11→T g 1 3 9→F g 2 5 7→T g 4 6 7→T g 0 1 2→T g 11 12 13→T g 2 4 6→F g 8 10 11→False:=
 fun a0 a1 a2 _a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=t fun p=>o1127 g a6 a0 p a7
 have u8:=f fun p=>o433 g a6 p u2
 have u9:=t fun p=>o1390 g u2 u0 p a7
 have u10:=f fun p=>o544 g u4 u2 p
 have u11:=t fun p=>o1372 g u4 u2 p a7
 have u12:=f fun p=>o1448 g u4 p
 have u13:=t fun p=>o1394 g u5 u0 u3 p
 have u14:=f fun p=>o299 g a4 p u7
 have u15:=f fun p=>o439 g u6 p u9
 have u16:=f fun p=>o477 g p u13 a5
 have u17:=f fun p=>o574 g p u13 a5
 have u18:=t fun p=>o968 g a1 p u15 u1
 have u19:=f fun p=>o1025 g a1 p u14 u16
 have u20:=f fun p=>o1029 g p a0 u14 u16
 have u21:=t fun p=>o1125 g a6 a0 p u17
 have u22:=t fun p=>o682 g p u19 u10 u12
 have u23:=f fun p=>o326 g p u21 u11
 have u24:=t fun p=>o897 g u22 p u20 u8
 o870 g u24 u18 u23 a2
private lemma r138 (g:Ctx):F g 1 2 5→T g 1 4 7→F g 2 5 7→F g 4 6 11→F g 6 11 12→T g 5 8 10→T g 4 6 7→T g 1 3 9→F g 5 8 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o962 g p a6 a0 a2
 have u1:=t fun p=>o967 g a7 a0 p a8
 have u2:=t fun p=>o633 g p u0 a3 a4
 have u3:=f fun p=>o326 g p u1 a5
 o870 g u2 a1 u3 a2
private lemma r139 (g:Ctx):T g 4 9 12→F g 2 5 7→T g 0 1 2→T g 11 12 13→T g 1 3 6→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r22 g p
 have u9:=t fun p=>r128 g p a2 a3
 have u10:=t fun p=>r131 g p a1 a2 a3 a4
 have u11:=f fun p=>o579 g u3 p a3
 have u12:=f fun p=>o247 g u0 u4 p
 have u13:=t fun p=>o208 g u5 u3 p
 have u14:=f fun p=>o1448 g u5 p
 have u15:=f fun p=>o546 g u5 u6 p
 have u16:=t fun p=>o1394 g u6 u0 u4 p
 have u17:=f fun p=>o292 g a2 p u7
 have u18:=f fun p=>o566 g u9 p a3
 have u19:=t fun p=>o197 g p u11 a0
 have u20:=t fun p=>o1379 g u5 u6 p u11
 have u21:=f fun p=>o552 g u13 p a3
 have u22:=t fun p=>o841 g u0 u4 p u14
 have u23:=f fun p=>o574 g p u16 a3
 have u24:=f fun p=>r132 g p a1 u17 a4 u9 u10 a3
 have u25:=t fun p=>o1333 g a0 p u12 u18
 have u26:=f fun p=>o231 g p u20 u23
 have u27:=f fun p=>o277 g p u22 u24
 have u28:=t fun p=>o98 g u7 u25 p
 have u29:=f fun p=>o390 g u10 p u25
 have u30:=t fun p=>o1372 g u5 u3 p u27
 have u31:=t fun p=>o1390 g u3 u0 p u27
 have u32:=f fun p=>o297 g a2 p u28
 have u33:=f fun p=>o439 g u7 p u31
 have u34:=t fun p=>o40 g u32 p a4
 have u35:=t fun p=>r135 g p u34 a3 a1 a2 a4
 have u36:=f fun p=>o321 g p u35 u25
 have u37:=f fun p=>o428 g u35 u25 p
 have u38:=t fun p=>r136 g p u35 a3 u37 a1 a4 u29
 have u39:=t fun p=>o968 g u38 p u33 u1
 have u40:=f fun p=>r137 g p u38 a1 u25 a2 a3 u35 u27
 have u41:=t fun p=>o801 g u29 u40 u21 p
 have u42:=t fun p=>o802 g u29 u40 p u14
 have u43:=f fun p=>o1253 g p u29 u40 u21
 have u44:=t fun p=>r138 g p u39 a1 u40 u21 u30 u25 u38 u26
 have u45:=t fun p=>o1428 g u16 u41 u24 p
 have u46:=f fun p=>o156 g u43 u15 p
 have u47:=f fun p=>o295 g a2 u44 p
 have u48:=f fun p=>o296 g a2 u44 p
 have u49:=f fun p=>o578 g p u45 u8
 have u50:=f fun p=>o155 g u46 u15 p
 have u51:=f fun p=>o1131 g p u19 u47 u23
 have u52:=f fun p=>o1163 g p u42 u48 u49
 have u53:=f fun p=>o882 g p u38 u36 u51
 have u54:=f fun p=>o1067 g p u32 u52 u21
 o629 g u53 u54 u50 u2
private lemma r140 (g:Ctx):F g 2 5 7→T g 1 3 6→T g 0 1 2→T g 11 12 13→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>r131 g p a0 a2 a3 a1
 have u8:=f fun p=>r139 g p a0 a2 a3 a1
 have u9:=f fun p=>o579 g u3 p a3
 have u10:=f fun p=>o546 g u5 u6 p
 have u11:=t fun p=>o1394 g u6 u0 u4 p
 have u12:=t fun p=>o1379 g u5 u6 p u9
 have u13:=t fun p=>o808 g p u8 u10 u2
 have u14:=f fun p=>o574 g p u11 a3
 have u15:=t fun p=>o1167 g u13 p u0 u1
 have u16:=f fun p=>o231 g p u12 u14
 have u17:=t fun p=>o959 g a1 u15 p a0
 have u18:=t fun p=>o1089 g u7 u13 p u16
 o295 g a2 u17 u18
private lemma r141 (g:Ctx):T g 2 5 7→T g 5 7 11→T g 11 12 13→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1450 g p
 have u4:=f fun p=>o463 g a0 a1 p
 have u5:=t fun p=>r96 g p a2
 have u6:=t fun p=>o218 g p u2 a1
 have u7:=f fun p=>o272 g p u5 u4
 have u8:=f fun p=>o454 g a0 u6 p
 have u9:=f fun p=>o273 g p u5 u7
 have u10:=f fun p=>o245 g u0 u8 p
 have u11:=t fun p=>o1390 g u1 u0 u8 p
 have u12:=t fun p=>o1396 g u3 u10 u9 p
 o590 g u11 u12 a2
private lemma r142 (g:Ctx):T g 1 3 9→T g 0 1 2→T g 11 12 13→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>r96 g p a2
 have u7:=t fun p=>r128 g p a1 a2
 have u8:=t fun p=>o1394 g u5 u0 u4 p
 have u9:=f fun p=>o586 g u1 p u6
 have u10:=f fun p=>r141 g p u7 a2
 have u11:=f fun p=>o477 g p u8 a2
 have u12:=t fun p=>o256 g p u9 u2
 have u13:=f fun p=>r140 g u10 p a1 a2
 have u14:=t fun p=>o59 g u13 p a0
 have u15:=t fun p=>o61 g u13 p a0
 have u16:=t fun p=>o990 g u14 u12 u3 p
 have u17:=t fun p=>o1033 g u14 u2 p u11
 have u18:=f fun p=>o423 g u16 p u6
 have u19:=f fun p=>o299 g a1 u17 p
 have u20:=t fun p=>o1246 g u15 u5 u18 p
 have u21:=f fun p=>o90 g u16 p u19
 have u22:=f fun p=>o590 g p u20 a2
 o1206 g u15 u2 u21 u22
private lemma r143 (g:Ctx):T g 8 10 11→F g 1 2 5→T g 5 7 11→T g 3 9 10→T g 3 9 12→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>o566 g a2 p a5
 have u9:=f fun p=>o590 g a0 p a5
 have u10:=t fun p=>r96 g p a5
 have u11:=f fun p=>r141 g p a2 a5
 have u12:=f fun p=>o247 g u0 u4 p
 have u13:=f fun p=>o266 g p a0 u4
 have u14:=f fun p=>o546 g u5 u6 p
 have u15:=f fun p=>o519 g a3 p u10
 have u16:=f fun p=>o93 g u7 p u11
 have u17:=t fun p=>o1257 g a4 p u12 u8
 have u18:=f fun p=>o245 g u0 u13 p
 have u19:=t fun p=>o256 g p u15 u2
 have u20:=t fun p=>o1373 g u5 u2 p u15
 have u21:=f fun p=>o959 g p u17 a1 u11
 have u22:=t fun p=>o1396 g u6 u18 p u9
 have u23:=t fun p=>o207 g u5 u19 p
 have u24:=t fun p=>o273 g u22 u10 p
 have u25:=f fun p=>o562 g p u22 u10
 have u26:=f fun p=>o550 g u23 p u10
 have u27:=t fun p=>o272 g u24 u10 p
 have u28:=f fun p=>o221 g p u20 u25
 have u29:=f fun p=>o1012 g p a1 u11 u25
 have u30:=t fun p=>o1182 g a3 p u16 u25
 have u31:=f fun p=>o1301 g p u19 u16 u25
 have u32:=t fun p=>o753 g u21 p u26 u9
 have u33:=f fun p=>o503 g p a2 u27
 have u34:=f fun p=>o973 g p a1 u11 u28
 have u35:=t fun p=>o643 g p u29 u15 u9
 have u36:=f fun p=>o1095 g p u32 u11 u25
 have u37:=f fun p=>o1176 g p u19 u33 u25
 have u38:=t fun p=>o775 g u34 p u14 u1
 have u39:=t fun p=>o889 g u35 p u36 u37
 have u40:=t fun p=>o1334 g u38 p u26 u9
 have u41:=f fun p=>o313 g u39 p u30
 have u42:=f fun p=>o1169 g p u40 u33 u25
 o698 g u3 u41 u42 u31
private lemma r144 (g:Ctx):T g 4 6 11→T g 3 4 6→F g 7 11 12→F g 4 7 11→F g 3 5 7→T g 5 8 10→F g 4 6 9→F g 5 8 11→False:=
 fun a0 a1 _a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1451 g p
 have u6:=t fun p=>o168 g p a3 a0
 have u7:=f fun p=>o234 g a5 p a7
 have u8:=t fun p=>o1188 g a1 a0 p a7
 have u9:=f fun p=>o544 g u4 u1 p
 have u10:=f fun p=>o1448 g u4 p
 have u11:=t fun p=>o1390 g u1 u0 p u7
 have u12:=f fun p=>o337 g p u8 a5
 have u13:=f fun p=>o401 g p u8 a5
 have u14:=f fun p=>o439 g u5 p u11
 have u15:=f fun p=>o874 g p u5 u12 a4
 have u16:=f fun p=>o963 g p u2 u13 a4
 have u17:=f fun p=>o1087 g p u6 u13 a4
 have u18:=f fun p=>o1060 g p u16 u14 u3
 have u19:=f fun p=>o891 g p u15 u17 a6
 o645 g u19 u18 u9 u10
private lemma r145 (g:Ctx):F g 0 1 9→F g 4 6 11→T g 7 8 10→F g 1 3 6→F g 5 8 11→T g 5 8 10→F g 1 2 5→F g 2 5 7→F g 6 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1442 g p
 have u3:=f fun p=>o1444 g p
 have u4:=t fun p=>o1445 g p
 have u5:=f fun p=>o1446 g p
 have u6:=f fun p=>o1447 g p
 have u7:=t fun p=>o1449 g p
 have u8:=t fun p=>o1450 g p
 have u9:=t fun p=>o1451 g p
 have u10:=t fun p=>o736 g a6 a7 p u1
 have u11:=f fun p=>o106 g p u2 a7
 have u12:=f fun p=>o247 g u0 u6 p
 have u13:=f fun p=>o543 g u7 u4 p
 have u14:=f fun p=>o544 g u7 u4 p
 have u15:=f fun p=>o1448 g u7 p
 have u16:=f fun p=>o546 g u7 u8 p
 have u17:=f fun p=>o439 g u9 p a2
 have u18:=f fun p=>o497 g p u10 a2
 have u19:=t fun p=>o251 g u12 p u4
 have u20:=t fun p=>o645 g a0 p u14 u15
 have u21:=t fun p=>o646 g a0 p u16 u3
 have u22:=t fun p=>o1045 g u20 a6 p a4
 have u23:=t fun p=>o1060 g u20 p u17 u6
 have u24:=t fun p=>o1081 g u21 p a1 a8
 have u25:=f fun p=>o326 g p u22 a5
 have u26:=t fun p=>o963 g u23 u5 p u18
 have u27:=f fun p=>o962 g u24 p a6 a7
 have u28:=f fun p=>o858 g p u24 u25 u11
 have u29:=f fun p=>o401 g u26 p a5
 have u30:=f fun p=>o1313 g p u27 u0 u6
 have u31:=f fun p=>o1203 g p u4 u29 a4
 have u32:=f fun p=>o1209 g p u19 u29 a4
 have u33:=t fun p=>o634 g u28 p u30 u13
 have u34:=t fun p=>o690 g p u30 u14 u15
 have u35:=t fun p=>o971 g u33 u5 p u32
 have u36:=t fun p=>o900 g u34 p a3 u31
 have u37:=f fun p=>o413 g u35 p a2
 have u38:=f fun p=>o868 g u36 p u25 a7
 o975 g u33 u38 u37 u1
private lemma r146 (g:Ctx):F g 4 6 7→T g 0 1 9→F g 2 5 7→F g 1 3 9→T g 5 8 10→F g 5 8 11→F g 1 2 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o763 g p a0 u0 u1
 have u7:=t fun p=>o828 g a0 u0 u1 p
 have u8:=f fun p=>o1313 g p a0 u0 u4
 have u9:=f fun p=>o496 g p u5 u2
 have u10:=f fun p=>o544 g u5 u2 p
 have u11:=f fun p=>o1448 g u5 p
 have u12:=f fun p=>o232 g p u7 a5
 have u13:=t fun p=>o955 g u6 u3 p u9
 have u14:=t fun p=>o774 g p u8 u10 u11
 have u15:=f fun p=>o401 g u13 p a4
 have u16:=t fun p=>o974 g u14 a6 p u12
 have u17:=t fun p=>o976 g u14 p u0 u1
 have u18:=f fun p=>o1203 g p u2 u15 a5
 have u19:=f fun p=>o326 g p u16 a4
 have u20:=f fun p=>o60 g a3 u18 p
 have u21:=f fun p=>o872 g p u17 u19 a2
 o15 g u21 u20 a1
private lemma r147 (g:Ctx):F g 2 3 4→F g 6 7 10→T g 11 12 13→F g 2 5 7→F g 1 2 5→F g 1 3 9→T g 5 8 10→T g 7 8 10→F g 1 3 6→F g 1 2 4→F g 7 11 12→False:=
 fun a0 _a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r22 g p
 have u9:=t fun p=>o736 g a4 a3 p u1
 have u10:=t fun p=>o750 g a8 p u0 u1
 have u11:=t fun p=>o208 g u5 u2 p
 have u12:=f fun p=>o544 g u5 u2 p
 have u13:=f fun p=>o1448 g u5 p
 have u14:=t fun p=>o1394 g u6 u0 u4 p
 have u15:=f fun p=>o439 g u7 p a7
 have u16:=f fun p=>o497 g p u9 a7
 have u17:=f fun p=>o557 g u9 a7 p
 have u18:=f fun p=>o552 g u11 p a2
 have u19:=f fun p=>o574 g p u14 a2
 have u20:=f fun p=>o187 g u15 u4 p
 have u21:=f fun p=>o1307 g p u2 u15 u4
 have u22:=t fun p=>o698 g u3 a0 p u21
 have u23:=f fun p=>r144 g p u22 a10 u20 u16 a6 u21 u19
 have u24:=t fun p=>o731 g a9 p u23 u18
 have u25:=t fun p=>r145 g p u23 a7 a8 u19 a6 a4 a3 u18
 have u26:=t fun p=>r146 g p u25 a3 a5 a6 u19 a4
 have u27:=f fun p=>o962 g p u26 a4 a3
 have u28:=t fun p=>o1087 g u24 u26 p u16
 have u29:=f fun p=>o64 g u27 u21 p
 have u30:=t fun p=>o770 g u27 u23 u18 p
 have u31:=t fun p=>o771 g u27 u23 p u13
 have u32:=f fun p=>o401 g u28 p a6
 have u33:=t fun p=>o774 g u29 p u12 u13
 have u34:=t fun p=>o1428 g u14 u30 u17 p
 have u35:=f fun p=>o1191 g p u33 u32 u19
 have u36:=f fun p=>o578 g p u34 u8
 have u37:=t fun p=>o888 g u25 p a0 u35
 have u38:=f fun p=>o317 g u37 u28 p
 have u39:=f fun p=>o318 g u37 p u10
 have u40:=f fun p=>o1266 g p u31 u38 u36
 o724 g u3 u39 u40 u18
private lemma r148 (g:Ctx):T g 0 1 9→T g 2 3 4→T g 5 7 10→F g 5 8 11→F g 8 10 13→T g 5 8 10→F g 7 11 12→T g 3 4 7→F g 2 5 7→F g 4 6 9→F g 6 11 12→F g 1 3 6→F g 3 6 9→F g 1 3 9→F g 1 2 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1450 g p
 have u4:=f fun p=>o314 g p a1 a7
 have u5:=f fun p=>o394 g a1 a7 p
 have u6:=f fun p=>o957 g p a7 a14 a8
 have u7:=t fun p=>r146 g p a0 a8 a13 a5 a3 a14
 have u8:=f fun p=>o247 g u0 u1 p
 have u9:=f fun p=>o1448 g u2 p
 have u10:=t fun p=>o1378 g u2 u3 a3 p
 have u11:=t fun p=>o889 g a0 u4 p a12
 have u12:=f fun p=>o390 g a1 p u7
 have u13:=t fun p=>o745 g u6 u12 a9 p
 have u14:=t fun p=>o747 g u6 u12 p a10
 have u15:=t fun p=>o893 g a0 p u12 a9
 have u16:=t fun p=>o1404 g u13 u8 a6 p
 have u17:=t fun p=>o876 g u15 a7 p a8
 have u18:=t fun p=>o1428 g u10 u16 a4 p
 have u19:=f fun p=>o326 g u17 p a5
 have u20:=f fun p=>o564 g a2 p u18
 have u21:=f fun p=>o1115 g u11 p u19 a3
 have u22:=f fun p=>o1340 g u14 p u5 u20
 o756 g a11 u21 u22 u9
private lemma r149 (g:Ctx):T g 2 3 4→T g 5 8 10→F g 2 5 7→F g 5 8 11→F g 1 2 5→T g 7 8 10→F g 1 3 6→F g 6 11 12→F g 7 11 12→F g 1 3 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1441 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1451 g p
 have u5:=f fun p=>o233 g a1 p a3
 have u6:=t fun p=>o737 g a4 a2 p a8
 have u7:=t fun p=>o736 g a4 a2 p u0
 have u8:=f fun p=>o544 g u3 u1 p
 have u9:=f fun p=>o1448 g u3 p
 have u10:=t fun p=>o72 g a0 u4 p
 have u11:=f fun p=>o439 g u4 p a5
 have u12:=t fun p=>o224 g p u5 u6
 have u13:=f fun p=>o557 g u7 a5 p
 have u14:=t fun p=>o758 g a9 p u8 u9
 have u15:=f fun p=>o413 g u10 p a5
 have u16:=f fun p=>o1307 g p u1 u11 u2
 have u17:=t fun p=>o1219 g u14 p u11 u2
 have u18:=f fun p=>o1204 g p u1 u15 u2
 have u19:=f fun p=>o957 g p u17 a4 a2
 have u20:=f fun p=>r148 g p a0 u12 a3 u13 a1 a8 u17 a2 u16 a7 a6 u18 a9 a4
 have u21:=t fun p=>o645 g u20 p u8 u9
 have u22:=t fun p=>r145 g u20 p a5 a6 a3 a1 a4 a2 a7
 have u23:=t fun p=>o1045 g u21 a4 p a3
 have u24:=t fun p=>o1054 g u21 p u15 u2
 have u25:=f fun p=>o392 g a0 p u22
 have u26:=f fun p=>o326 g p u23 a1
 have u27:=t fun p=>o619 g p u19 u25 u16
 o868 g u27 u24 u26 a2
private lemma r150 (g:Ctx):F g 1 2 5→F g 1 3 9→F g 1 3 6→T g 11 12 13→F g 1 2 4→T g 5 7 11→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1442 g p
 have u2:=t fun p=>o1443 g p
 have u3:=f fun p=>o1444 g p
 have u4:=t fun p=>o1445 g p
 have u5:=f fun p=>o1446 g p
 have u6:=f fun p=>o1447 g p
 have u7:=t fun p=>o1449 g p
 have u8:=t fun p=>o1450 g p
 have u9:=t fun p=>o1451 g p
 have u10:=t fun p=>r96 g p a3
 have u11:=f fun p=>o566 g a5 p a3
 have u12:=f fun p=>r141 g p a5 a3
 have u13:=t fun p=>o204 g u1 a5 p
 have u14:=t fun p=>o218 g p u6 a5
 have u15:=f fun p=>o544 g u7 u4 p
 have u16:=f fun p=>o1448 g u7 p
 have u17:=f fun p=>o546 g u7 u8 p
 have u18:=t fun p=>o1394 g u8 u0 u6 p
 have u19:=f fun p=>o586 g u2 p u10
 have u20:=t fun p=>o92 g p u12 u9
 have u21:=f fun p=>o552 g u13 p a3
 have u22:=t fun p=>o758 g a1 p u15 u16
 have u23:=t fun p=>o759 g a1 p u17 u3
 have u24:=f fun p=>o533 g p u18 a3
 have u25:=f fun p=>o574 g p u18 a3
 have u26:=t fun p=>o152 g p u19 u22
 have u27:=f fun p=>r143 g p a0 a5 u26 u23 a3
 have u28:=t fun p=>o1372 g u7 u4 p u27
 have u29:=t fun p=>o1390 g u4 u0 p u27
 have u30:=f fun p=>o425 g u20 p u28
 have u31:=f fun p=>o439 g u9 p u29
 have u32:=f fun p=>o497 g p u14 u29
 have u33:=f fun p=>r149 g p u28 u12 u25 a0 u29 a2 u21 u11 a1
 have u34:=f fun p=>o1305 g p u4 u30 u25
 have u35:=f fun p=>o185 g u31 u24 p
 have u36:=t fun p=>r147 g u33 p a3 u12 a0 a1 u28 u29 a2 a4 u11
 have u37:=t fun p=>o698 g u5 u33 p u34
 have u38:=f fun p=>o480 g u37 p u36
 have u39:=f fun p=>r144 g p u37 u11 u35 u32 u28 u34 u25
 have u40:=f fun p=>r146 g u38 p u12 a1 u28 u25 a0
 r145 g u40 u39 u29 a2 u25 u28 a0 u12 u21
private lemma r151 (g:Ctx):F g 4 6 7→F g 3 6 9→F g 6 11 12→F g 2 3 9→F g 2 5 8→F g 5 8 11→F g 1 3 6→F g 7 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 _a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>o750 g a6 p u0 u1
 have u9:=f fun p=>o1313 g p a0 u0 u5
 have u10:=f fun p=>o544 g u6 u3 p
 have u11:=f fun p=>o1448 g u6 p
 have u12:=f fun p=>o546 g u6 u7 p
 have u13:=f fun p=>o198 g u9 u10 p
 have u14:=t fun p=>o774 g p u9 u10 u11
 have u15:=f fun p=>o199 g u13 u12 p
 have u16:=t fun p=>o970 g u14 u4 p a1
 have u17:=f fun p=>o318 g p u16 u8
 have u18:=f fun p=>o1115 g u16 p a4 a5
 have u19:=f fun p=>o885 g p u14 u17 a3
 have u20:=f fun p=>o1070 g p a6 u18 a2
 o637 g u19 u20 u15 u2
private lemma r152 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 1 3 6→F g 6 11 12→F g 2 5 8→F g 5 8 11→F g 5 10 11→F g 3 5 10→T g 0 1 9→F g 3 6 9→F g 2 3 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1450 g p
 have u4:=t fun p=>o888 g a8 a0 a1 p
 have u5:=t fun p=>o889 g a8 a0 p a9
 have u6:=f fun p=>o544 g u2 u1 p
 have u7:=f fun p=>o1448 g u2 p
 have u8:=f fun p=>o546 g u2 u3 p
 have u9:=f fun p=>o1192 g u4 p a7 a6
 have u10:=f fun p=>o1115 g u5 p a4 a5
 have u11:=f fun p=>o198 g u9 u6 p
 have u12:=t fun p=>o774 g p u9 u6 u7
 have u13:=f fun p=>o1070 g p a2 u10 a3
 have u14:=f fun p=>o199 g u11 u8 p
 have u15:=f fun p=>o885 g p u12 a0 a10
 o637 g u15 u13 u14 u0
private lemma r153 (g:Ctx):F g 4 6 11→F g 8 10 13→F g 3 5 10→T g 0 1 9→F g 7 11 12→F g 3 6 9→F g 6 11 12→F g 1 3 6→F g 2 5 8→F g 5 8 11→F g 5 10 11→F g 2 3 9→F g 1 3 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>r22 g p
 have u7:=t fun p=>r151 g p a5 a6 a11 a8 a9 a7 a4
 have u8:=t fun p=>o747 g a12 p a0 a6
 have u9:=t fun p=>o750 g a7 p u0 u1
 have u10:=f fun p=>o247 g u0 u3 p
 have u11:=f fun p=>o1448 g u4 p
 have u12:=t fun p=>o1378 g u4 u5 a9 p
 have u13:=f fun p=>o390 g p u8 u7
 have u14:=t fun p=>r152 g p u13 a7 a6 a8 a9 a10 a2 a3 a5 a11
 have u15:=f fun p=>o318 g u14 p u9
 have u16:=t fun p=>o721 g u2 u15 a5 p
 have u17:=t fun p=>o724 g u2 u15 p a6
 have u18:=f fun p=>o970 g p u2 u15 a5
 have u19:=t fun p=>o1404 g u16 u10 a4 p
 have u20:=t fun p=>o12 g p u18 a3
 have u21:=t fun p=>o1428 g u12 u19 a1 p
 have u22:=f fun p=>o308 g u20 p u7
 have u23:=f fun p=>o578 g p u21 u6
 have u24:=t fun p=>o771 g u22 a0 p u11
 o1266 g u17 u24 a2 u23
private lemma r154 (g:Ctx):T g 5 8 10→T g 0 1 9→F g 2 5 8→F g 5 8 11→F g 1 3 6→F g 7 11 12→T g 3 4 7→T g 3 4 5→F g 1 3 4→F g 3 5 8→F g 3 5 10→F g 6 11 12→F g 2 3 9→False:=
 fun a0 a1 a2 a3 a4 a5 _a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>o233 g a0 p a3
 have u8:=f fun p=>o234 g a0 p a3
 have u9:=f fun p=>o479 g a7 p a0
 have u10:=f fun p=>o1203 g p u1 a9 a3
 have u11:=f fun p=>o35 g u2 a8 p
 have u12:=f fun p=>o247 g u0 u3 p
 have u13:=t fun p=>o1370 g u4 u1 p u3
 have u14:=f fun p=>o1448 g u4 p
 have u15:=t fun p=>o1378 g u4 u5 a3 p
 have u16:=t fun p=>o1390 g u1 u0 p u8
 have u17:=f fun p=>o1305 g p u1 u9 a3
 have u18:=t fun p=>o214 g u13 a0 p
 have u19:=f fun p=>o557 g u13 u16 p
 have u20:=t fun p=>r153 g p u19 a10 a1 a5 u10 a11 a4 a2 a3 u7 a12 a8
 have u21:=f fun p=>o1125 g p u20 a2 a3
 have u22:=f fun p=>o1188 g p u20 a9 a3
 have u23:=t fun p=>o729 g u11 u21 u17 p
 have u24:=t fun p=>o891 g a1 p u21 u17
 have u25:=t fun p=>o698 g u2 p u22 u17
 have u26:=t fun p=>o1404 g u23 u12 a5 p
 have u27:=f fun p=>o323 g u24 u6 p
 have u28:=f fun p=>o313 g p u25 a7
 have u29:=t fun p=>o1428 g u15 u26 u19 p
 have u30:=t fun p=>o889 g a1 u28 p u10
 have u31:=f fun p=>o564 g u18 p u29
 have u32:=f fun p=>o1115 g u30 p a2 a3
 have u33:=f fun p=>o1340 g u20 p u27 u31
 o756 g a4 u32 u33 u14
private lemma r155 (g:Ctx):T g 0 1 9→F g 2 5 8→T g 11 12 13→F g 1 3 6→F g 7 11 12→T g 1 3 5→F g 1 3 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1443 g p
 have u3:=f fun p=>o1444 g p
 have u4:=t fun p=>o1445 g p
 have u5:=f fun p=>o1446 g p
 have u6:=f fun p=>o1447 g p
 have u7:=t fun p=>o1449 g p
 have u8:=t fun p=>o1450 g p
 have u9:=t fun p=>o1451 g p
 have u10:=t fun p=>r96 g p a2
 have u11:=t fun p=>o7 g p a6 a0
 have u12:=f fun p=>o39 g u5 a3 p
 have u13:=f fun p=>o42 g u5 a6 p
 have u14:=t fun p=>o208 g u7 u4 p
 have u15:=f fun p=>o544 g u7 u4 p
 have u16:=f fun p=>o1448 g u7 p
 have u17:=f fun p=>o546 g u7 u8 p
 have u18:=t fun p=>o1394 g u8 u0 u6 p
 have u19:=f fun p=>o586 g u2 p u10
 have u20:=f fun p=>o302 g u11 a5 p
 have u21:=f fun p=>o303 g u11 a5 p
 have u22:=f fun p=>o304 g u11 a5 p
 have u23:=t fun p=>o739 g u12 p u0 u1
 have u24:=f fun p=>o552 g u14 p a2
 have u25:=t fun p=>o743 g u13 p u15 u16
 have u26:=t fun p=>o758 g a6 p u15 u16
 have u27:=t fun p=>o759 g a6 p u17 u3
 have u28:=f fun p=>o574 g p u18 a2
 have u29:=t fun p=>o256 g p u19 u4
 have u30:=f fun p=>o1119 g p u26 a1 u28
 have u31:=f fun p=>o1128 g u9 p a1 u28
 have u32:=f fun p=>o1203 g p u4 u21 u28
 have u33:=t fun p=>o207 g u7 u29 p
 have u34:=t fun p=>o1254 g u27 p u31 a4
 have u35:=f fun p=>o1321 g p u8 u31 a4
 have u36:=f fun p=>o550 g u33 p u10
 have u37:=t fun p=>o115 g p u20 u34
 have u38:=f fun p=>o301 g u11 p u34
 have u39:=f fun p=>r154 g p a0 a1 u28 a3 a4 u34 u37 u38 u21 u22 u24 u30
 have u40:=f fun p=>o1108 g u23 p a1 u39
 have u41:=t fun p=>o1137 g u25 a1 u39 p
 have u42:=f fun p=>o590 g u41 p a2
 have u43:=t fun p=>o753 g a3 p u36 u42
 have u44:=t fun p=>o1396 g u8 u40 p u42
 have u45:=f fun p=>o1096 g p u43 a1 u39
 have u46:=f fun p=>o562 g p u44 u10
 have u47:=t fun p=>o889 g a0 p u45 u32
 have u48:=f fun p=>o970 g p u5 u45 u32
 have u49:=f fun p=>o313 g u47 p u37
 have u50:=t fun p=>o775 g u48 p u17 u3
 have u51:=t fun p=>o698 g u5 u49 p u35
 have u52:=t fun p=>o1334 g u50 p u36 u42
 o1169 g u51 u52 u20 u46
private lemma r156 (g:Ctx):T g 3 4 6→F g 3 5 8→T g 4 9 12→T g 11 12 13→F g 2 5 10→T g 2 6 11→T g 4 9 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>r96 g p a3
 have u7:=f fun p=>o472 g a5 p a3
 have u8:=t fun p=>o1370 g u4 u2 p u3
 have u9:=t fun p=>o1394 g u5 u0 u3 p
 have u10:=f fun p=>o586 g u1 p u6
 have u11:=f fun p=>o574 g p u9 a3
 have u12:=t fun p=>o256 g p u10 u2
 have u13:=f fun p=>o1188 g a0 p a1 u11
 have u14:=t fun p=>o207 g u4 u12 p
 have u15:=t fun p=>r127 g a6 p a4 a5 u7 u13
 have u16:=f fun p=>o550 g u14 p u6
 have u17:=f fun p=>o557 g u8 p u15
 have u18:=t fun p=>o1390 g u2 u0 u17 p
 have u19:=f fun p=>o234 g p u18 u11
 have u20:=f fun p=>o590 g u18 p a3
 have u21:=f fun p=>o1170 g a0 p a1 u19
 o1334 g a2 u21 u16 u20
private lemma r157 (g:Ctx):T g 0 1 2→T g 11 12 13→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>o1451 g p
 have u9:=t fun p=>r22 g p
 have u10:=t fun p=>r96 g p a1
 have u11:=t fun p=>r128 g p a0 a1
 have u12:=f fun p=>r142 g p a0 a1
 have u13:=f fun p=>o247 g u0 u5 p
 have u14:=t fun p=>o208 g u6 u3 p
 have u15:=f fun p=>o544 g u6 u3 p
 have u16:=t fun p=>o1370 g u6 u3 p u5
 have u17:=f fun p=>o1448 g u6 p
 have u18:=f fun p=>o546 g u6 u7 p
 have u19:=t fun p=>o1394 g u7 u0 u5 p
 have u20:=f fun p=>o292 g a0 p u8
 have u21:=t fun p=>o283 g u10 a1 p
 have u22:=f fun p=>o586 g u1 p u10
 have u23:=f fun p=>o566 g u11 p a1
 have u24:=f fun p=>r141 g p u11 a1
 have u25:=f fun p=>o552 g u14 p a1
 have u26:=t fun p=>o758 g u12 p u15 u17
 have u27:=t fun p=>o759 g u12 p u18 u2
 have u28:=f fun p=>o518 g p u19 a1
 have u29:=f fun p=>o574 g p u19 a1
 have u30:=t fun p=>o256 g p u22 u3
 have u31:=f fun p=>r140 g u24 p a0 a1
 have u32:=t fun p=>o207 g u6 u30 p
 have u33:=f fun p=>o39 g u4 u31 p
 have u34:=t fun p=>r150 g p u12 u31 a1 u20 u11
 have u35:=f fun p=>o551 g u32 p u21
 have u36:=t fun p=>o4 g a0 u34 p
 have u37:=t fun p=>o38 g u4 p u34
 have u38:=f fun p=>o295 g a0 u34 p
 have u39:=f fun p=>o296 g a0 u34 p
 have u40:=f fun p=>o1119 g p u26 u38 u29
 have u41:=f fun p=>o1128 g u8 p u38 u29
 have u42:=f fun p=>r155 g p u38 a1 u31 u23 u37 u12
 have u43:=f fun p=>o192 g u41 u23 p
 have u44:=t fun p=>o1254 g u27 p u41 u23
 have u45:=f fun p=>o1321 g p u7 u41 u23
 have u46:=t fun p=>o645 g u42 p u15 u17
 have u47:=t fun p=>o646 g u42 p u18 u2
 have u48:=f fun p=>o191 g u43 u23 p
 have u49:=t fun p=>o1040 g u46 u4 p u28
 have u50:=t fun p=>o1075 g u47 u33 p u25
 have u51:=t fun p=>o1078 g u47 u31 p u25
 have u52:=t fun p=>o1074 g u47 u20 p u48
 have u53:=f fun p=>o81 g u49 p u38
 have u54:=f fun p=>o1115 g p u51 u38 u29
 have u55:=f fun p=>o1203 g p u3 u53 u29
 have u56:=t fun p=>o1072 g u47 u4 u54 p
 have u57:=t fun p=>o721 g u4 u54 u55 p
 have u58:=t fun p=>o722 g u4 u54 u55 p
 have u59:=f fun p=>o970 g p u4 u54 u55
 have u60:=f fun p=>o548 g u6 u57 p
 have u61:=t fun p=>o1381 g u6 u57 p u17
 have u62:=t fun p=>o1404 g u57 u13 u23 p
 have u63:=t fun p=>o1405 g u57 u13 p u17
 have u64:=t fun p=>o774 g u59 p u15 u17
 have u65:=t fun p=>o775 g u59 p u18 u2
 have u66:=t fun p=>o727 g u4 u40 p u60
 have u67:=t fun p=>o228 g u11 u61 p
 have u68:=f fun p=>o596 g u19 u62 p
 have u69:=f fun p=>o1131 g p u64 u38 u29
 have u70:=f fun p=>o570 g u67 p u9
 have u71:=t fun p=>o1417 g u58 u35 p u68
 have u72:=t fun p=>o733 g u20 u69 p u60
 have u73:=f fun p=>r156 g p u53 u65 a1 u39 u50 u72
 have u74:=t fun p=>o698 g u4 p u73 u45
 have u75:=t fun p=>o72 g u74 u8 p
 have u76:=f fun p=>o393 g u74 u44 p
 have u77:=f fun p=>o396 g u74 u44 p
 have u78:=f fun p=>o1113 g u74 p u38 u29
 have u79:=f fun p=>o420 g u75 p u63
 have u80:=f fun p=>o1344 g p u71 u77 u70
 have u81:=t fun p=>o1076 g u47 p u78 u48
 have u82:=t fun p=>o1282 g u66 u78 p u17
 have u83:=t fun p=>o1079 g u47 p u79 u23
 have u84:=t fun p=>o1073 g u47 u20 p u80
 have u85:=t fun p=>o1159 g u52 u82 u38 p
 have u86:=t fun p=>o1160 g u52 u82 u39 p
 have u87:=f fun p=>o451 g u84 p u10
 have u88:=f fun p=>o312 g u36 p u85
 have u89:=f fun p=>o576 g u85 p u9
 have u90:=f fun p=>o578 g u86 p u9
 have u91:=t fun p=>o1355 g u72 u76 p u89
 have u92:=t fun p=>o1428 g u19 u62 p u90
 have u93:=f fun p=>o372 g u83 p u91
 have u94:=f fun p=>o557 g u16 p u92
 have u95:=t fun p=>o1214 g u51 u93 u94 p
 have u96:=f fun p=>o234 g p u95 u29
 have u97:=f fun p=>o590 g u95 p a1
 have u98:=f fun p=>o982 g u81 p u88 u96
 o1251 g u56 u98 u87 u97
private lemma r158 (g:Ctx):F g 5 8 10→F g 1 3 6→F g 3 4 6→T g 11 12 13→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>r96 g p a3
 have u8:=f fun p=>r157 g p a3
 have u9:=t fun p=>o208 g u5 u2 p
 have u10:=f fun p=>o496 g p u5 u2
 have u11:=t fun p=>o1370 g u5 u2 p u4
 have u12:=t fun p=>o1372 g u5 u2 a0 p
 have u13:=t fun p=>o1394 g u6 u0 u4 p
 have u14:=f fun p=>o586 g u1 p u7
 have u15:=f fun p=>o1 g u8 u3 p
 have u16:=f fun p=>o552 g u9 p a3
 have u17:=t fun p=>o602 g u8 u3 p u10
 have u18:=f fun p=>o266 g p u12 u4
 have u19:=f fun p=>o590 g u12 p a3
 have u20:=f fun p=>o574 g p u13 a3
 have u21:=t fun p=>o256 g p u14 u2
 have u22:=t fun p=>o624 g u15 a1 p u16
 have u23:=f fun p=>o400 g u17 p u11
 have u24:=f fun p=>o245 g u0 u18 p
 have u25:=t fun p=>o1380 g u5 u6 p u19
 have u26:=t fun p=>o207 g u5 u21 p
 have u27:=t fun p=>o1396 g u6 u24 p u19
 have u28:=f fun p=>o468 g p u25 u7
 have u29:=f fun p=>o524 g p u25 u7
 have u30:=f fun p=>o550 g u26 p u7
 have u31:=t fun p=>o273 g u27 u7 p
 have u32:=f fun p=>o562 g p u27 u7
 have u33:=t fun p=>o147 g p u30 u22
 have u34:=t fun p=>o272 g u31 u7 p
 have u35:=f fun p=>o1176 g p u21 u23 u32
 have u36:=t fun p=>o603 g u8 u3 p u35
 have u37:=t fun p=>o1094 g u36 u33 p u29
 have u38:=t fun p=>o1095 g u36 u33 p u32
 have u39:=f fun p=>o424 g u37 p u11
 have u40:=f fun p=>o353 g p u38 u11
 have u41:=f fun p=>o463 g u38 p u34
 have u42:=t fun p=>o1179 g u33 p u39 u32
 have u43:=f fun p=>o1301 g p u21 u39 u32
 have u44:=f fun p=>o46 g p u37 u40
 have u45:=f fun p=>o857 g p u42 u8 u40
 have u46:=t fun p=>o619 g u15 p a2 u43
 have u47:=f fun p=>r111 g p u19 u41 u44 u16 u40 u20 u7 u43 u23
 have u48:=f fun p=>o981 g u46 p u40 u28
 o674 g u45 u48 u47 u19
private lemma r159 (g:Ctx):F g 1 3 6→F g 3 4 6→T g 11 12 13→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=t fun p=>r96 g p a2
 have u8:=f fun p=>r157 g p a2
 have u9:=t fun p=>r158 g p a0 a1 a2
 have u10:=t fun p=>o208 g u4 u1 p
 have u11:=f fun p=>o496 g p u4 u1
 have u12:=t fun p=>o1370 g u4 u1 p u3
 have u13:=t fun p=>o1394 g u5 u0 u3 p
 have u14:=f fun p=>o1 g u8 u2 p
 have u15:=f fun p=>o572 g u9 p u7
 have u16:=f fun p=>o552 g u10 p a2
 have u17:=t fun p=>o602 g u8 u2 p u11
 have u18:=f fun p=>o574 g p u13 a2
 have u19:=t fun p=>o1390 g u1 u0 p u15
 have u20:=t fun p=>o624 g u14 a0 p u16
 have u21:=f fun p=>o401 g u17 p u9
 have u22:=f fun p=>o439 g u6 p u19
 have u23:=f fun p=>o454 g p u12 u19
 have u24:=f fun p=>o1203 g p u1 u21 u18
 have u25:=t fun p=>o1213 g u20 p u22 u3
 have u26:=f fun p=>o1307 g p u1 u22 u3
 have u27:=t fun p=>o603 g u8 u2 p u24
 have u28:=t fun p=>o619 g u14 p a1 u26
 have u29:=t fun p=>o1115 g u27 u20 p u18
 have u30:=t fun p=>o957 g u28 u25 p u23
 o354 g u30 u29 u9
private lemma r160 (g:Ctx):F g 1 3 9→T g 5 8 10→F g 0 1 2→T g 2 3 6→F g 5 8 11→F g 6 11 12→T g 1 3 6→F g 3 4 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>o234 g a1 p a4
 have u8:=t fun p=>o54 g p a7 a6
 have u9:=f fun p=>o1 g a2 u2 p
 have u10:=f fun p=>o543 g u4 u1 p
 have u11:=t fun p=>o1370 g u4 u1 p u3
 have u12:=f fun p=>o1448 g u4 p
 have u13:=f fun p=>o546 g u4 u5 p
 have u14:=t fun p=>o1378 g u4 u5 a4 p
 have u15:=t fun p=>o1390 g u1 u0 p u7
 have u16:=t fun p=>o625 g u9 a0 p u10
 have u17:=t fun p=>o214 g u11 a1 p
 have u18:=t fun p=>o626 g u9 a0 p u13
 have u19:=f fun p=>o439 g u6 p u15
 have u20:=f fun p=>o454 g p u11 u15
 have u21:=f fun p=>o557 g u11 u15 p
 have u22:=t fun p=>o1221 g u16 p u0 u3
 have u23:=t fun p=>o1253 g u18 a7 p a5
 have u24:=t fun p=>o1219 g u16 p u19 u3
 have u25:=t fun p=>o959 g a6 u22 p u20
 have u26:=f fun p=>o364 g u8 u24 p
 have u27:=f fun p=>o354 g u25 p a1
 have u28:=f fun p=>o1115 g a3 p u27 a4
 have u29:=f fun p=>o1119 g p u16 u27 a4
 have u30:=t fun p=>o607 g a2 u2 u29 p
 have u31:=t fun p=>o1284 g u30 u28 a5 p
 have u32:=t fun p=>o1285 g u30 u28 p u12
 have u33:=t fun p=>o1428 g u14 u31 u21 p
 have u34:=t fun p=>o1340 g u23 u32 u26 p
 o564 g u17 u34 u33
private lemma r161 (g:Ctx):F g 2 3 9→T g 1 3 9→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1446 g p
 have u1:=t fun p=>o43 g p a0 a1
 o44 g u0 a0 u1
private lemma r162 (g:Ctx):F g 2 5 8→T g 5 8 10→F g 5 8 11→F g 6 11 12→T g 4 6 7→F g 0 1 2→F g 12 13 15→T g 2 3 9→T g 4 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>o234 g a1 p a2
 have u8:=f fun p=>o1119 g a7 p a0 a2
 have u9:=f fun p=>o1131 g p a8 a0 a2
 have u10:=f fun p=>o1134 g p u1 a0 a2
 have u11:=f fun p=>o543 g u4 u1 p
 have u12:=f fun p=>o544 g u4 u1 p
 have u13:=t fun p=>o1370 g u4 u1 p u3
 have u14:=f fun p=>o1448 g u4 p
 have u15:=f fun p=>o546 g u4 u5 p
 have u16:=t fun p=>o1378 g u4 u5 a2 p
 have u17:=t fun p=>o1390 g u1 u0 p u7
 have u18:=f fun p=>o154 g u8 u11 p
 have u19:=t fun p=>o214 g u13 a1 p
 have u20:=t fun p=>o682 g p u8 u12 u14
 have u21:=f fun p=>o1291 g p u8 u12 u14
 have u22:=f fun p=>o382 g p u13 u17
 have u23:=f fun p=>o439 g u6 p u17
 have u24:=f fun p=>o557 g u13 u17 p
 have u25:=f fun p=>o1298 g p u18 u15 a6
 have u26:=t fun p=>o895 g u20 a5 p u9
 have u27:=t fun p=>o896 g u20 a5 p u10
 have u28:=t fun p=>o610 g a5 u2 p u21
 have u29:=f fun p=>o1307 g p u1 u23 u3
 have u30:=t fun p=>o611 g a5 u2 p u25
 have u31:=f fun p=>o350 g u26 p a4
 have u32:=f fun p=>o352 g u26 u6 p
 have u33:=t fun p=>o898 g u20 p u31 u29
 have u34:=t fun p=>o1155 g u28 u31 p a3
 have u35:=t fun p=>o873 g u33 u6 p u22
 have u36:=f fun p=>o311 g u35 p a1
 have u37:=f fun p=>o1020 g u27 p u36 a2
 have u38:=t fun p=>o1165 g u30 u37 a3 p
 have u39:=t fun p=>o1166 g u30 u37 p u14
 have u40:=t fun p=>o1428 g u16 u38 u24 p
 have u41:=t fun p=>o1340 g u34 u39 u32 p
 o564 g u19 u41 u40
private lemma r163 (g:Ctx):T g 5 8 10→T g 1 3 6→F g 0 1 2→F g 5 8 11→F g 6 11 12→F g 12 13 15→T g 4 9 11→T g 2 3 6→F g 3 4 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=f fun p=>o234 g a0 p a3
 have u6:=t fun p=>r160 g p a0 a2 a7 a3 a4 a1 a8
 have u7:=t fun p=>o793 g a8 p u0 u1
 have u8:=f fun p=>o453 g p u4 u2
 have u9:=t fun p=>o1370 g u4 u2 p u3
 have u10:=t fun p=>o1390 g u2 u0 p u5
 have u11:=t fun p=>r161 g p u6
 have u12:=f fun p=>o454 g p u9 u10
 have u13:=t fun p=>r162 g p a0 a3 a4 u7 a2 a5 u11 a6
 have u14:=f fun p=>o354 g p u13 a0
 have u15:=f fun p=>o864 g p a2 u14 u8
 have u16:=f fun p=>o959 g a1 p u14 u12
 o676 g u15 u16 u0 u1
private lemma r164 (g:Ctx):F g 1 2 5→F g 10 11 12→F g 6 10 11→T g 1 3 6→F g 2 5 10→F g 0 1 2→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=t fun p=>o1445 g p
 have u1:=t fun p=>o1449 g p
 have u2:=f fun p=>o983 g a3 p a0 a4
 have u3:=f fun p=>o453 g p u1 u0
 have u4:=t fun p=>o680 g p u2 a2 a1
 o864 g u4 a5 a0 u3
private lemma r165 (g:Ctx):F g 3 4 6→T g 11 12 13→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>o1451 g p
 have u9:=t fun p=>r96 g p a1
 have u10:=f fun p=>r157 g p a1
 have u11:=t fun p=>r159 g p a0 a1
 have u12:=t fun p=>o208 g u6 u3 p
 have u13:=f fun p=>o544 g u6 u3 p
 have u14:=t fun p=>o1370 g u6 u3 p u5
 have u15:=f fun p=>o1448 g u6 p
 have u16:=f fun p=>o546 g u6 u7 p
 have u17:=t fun p=>o1394 g u7 u0 u5 p
 have u18:=f fun p=>o586 g u1 p u9
 have u19:=f fun p=>o370 g u11 p u3
 have u20:=f fun p=>o552 g u12 p a1
 have u21:=f fun p=>o574 g p u17 a1
 have u22:=f fun p=>o595 g u17 a1 p
 have u23:=t fun p=>o256 g p u18 u3
 have u24:=f fun p=>o119 g a0 u19 p
 have u25:=t fun p=>o603 g u10 u4 p u19
 have u26:=t fun p=>o207 g u6 u23 p
 have u27:=t fun p=>o807 g u24 p u13 u15
 have u28:=f fun p=>o550 g u26 p u9
 have u29:=f fun p=>r163 g p u11 u10 u21 u20 u22 u27 u25 a0
 have u30:=f fun p=>o205 g u26 p u29
 have u31:=t fun p=>o1372 g u6 u3 u29 p
 have u32:=f fun p=>o244 g u0 u30 p
 have u33:=f fun p=>o590 g u31 p a1
 have u34:=t fun p=>o798 g a0 p u28 u33
 have u35:=t fun p=>o1380 g u6 u7 p u33
 have u36:=t fun p=>o1396 g u7 u32 p u33
 have u37:=f fun p=>o386 g p u35 u9
 have u38:=f fun p=>o468 g p u35 u9
 have u39:=f fun p=>o562 g p u36 u9
 have u40:=t fun p=>r164 g p u33 u28 u11 u38 u10
 have u41:=f fun p=>o353 g u40 p u14
 have u42:=f fun p=>o93 g u8 p u41
 have u43:=f fun p=>o1095 g u25 p u41 u39
 have u44:=f fun p=>o1103 g p u34 u41 u39
 have u45:=f fun p=>o1109 g p u23 u41 u39
 have u46:=f fun p=>o1301 g p u23 u42 u39
 have u47:=f fun p=>o1258 g p u43 u28 u33
 have u48:=t fun p=>o614 g u10 p u44 u46
 have u49:=t fun p=>o683 g p u47 u16 u2
 have u50:=f fun p=>o1292 g p u47 u16 u2
 have u51:=f fun p=>o351 g u48 u8 p
 have u52:=t fun p=>o896 g u49 u10 p u45
 have u53:=t fun p=>o898 g u49 p u44 u46
 have u54:=t fun p=>o610 g u10 u4 p u50
 have u55:=t fun p=>o1157 g u54 p u28 u33
 have u56:=t fun p=>o980 g u52 u55 p u39
 have u57:=f fun p=>o310 g p u56 u14
 have u58:=f fun p=>o383 g u56 u14 p
 have u59:=f fun p=>o905 g u53 p u57 u37
 have u60:=f fun p=>o1342 g p u9 u51 u58
 o1156 g u54 u59 u60 u33
private lemma r166 (g:Ctx):F g 5 8 10→T g 2 3 6→F g 2 5 7→T g 11 12 13→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1450 g p
 have u8:=t fun p=>r96 g p a3
 have u9:=f fun p=>r157 g p a3
 have u10:=t fun p=>r165 g p a3
 have u11:=t fun p=>o1372 g u6 u3 a0 p
 have u12:=f fun p=>o546 g u6 u7 p
 have u13:=f fun p=>o586 g u1 p u8
 have u14:=t fun p=>o70 g a1 u10 p
 have u15:=f fun p=>o266 g p u11 u5
 have u16:=f fun p=>o590 g u11 p a3
 have u17:=t fun p=>o256 g p u13 u3
 have u18:=t fun p=>o1373 g u6 u3 p u13
 have u19:=f fun p=>o245 g u0 u15 p
 have u20:=t fun p=>o207 g u6 u17 p
 have u21:=t fun p=>o1396 g u7 u19 p u16
 have u22:=f fun p=>o550 g u20 p u8
 have u23:=f fun p=>o562 g p u21 u8
 have u24:=f fun p=>o221 g p u18 u23
 have u25:=f fun p=>o1095 g a1 p a2 u23
 have u26:=f fun p=>o1103 g u14 p a2 u23
 have u27:=f fun p=>o1250 g p u25 u22 u16
 have u28:=f fun p=>o1334 g p u26 u22 u16
 have u29:=t fun p=>o599 g u9 u4 p u27
 have u30:=t fun p=>o808 g p u28 u12 u2
 o1088 g u29 u30 a2 u24
private lemma r167 (g:Ctx):T g 2 3 4→F g 2 5 8→F g 5 8 9→T g 3 4 6→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=f fun p=>o1089 g a0 p a1 a2
 have u5:=f fun p=>o390 g a0 a3 p
 have u6:=f fun p=>o544 g u3 u1 p
 have u7:=f fun p=>o1448 g u3 p
 have u8:=f fun p=>o1313 g p u5 u0 u2
 o807 g u4 u8 u6 u7
private lemma r168 (g:Ctx):F g 3 6 9→T g 1 2 5→T g 11 12 13→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=f fun p=>r157 g p a2
 have u7:=t fun p=>r165 g p a2
 have u8:=f fun p=>o579 g u1 p a2
 have u9:=t fun p=>o38 g u2 p a1
 have u10:=f fun p=>o544 g u4 u1 p
 have u11:=t fun p=>o1370 g u4 u1 p u3
 have u12:=f fun p=>o1448 g u4 p
 have u13:=t fun p=>o1394 g u5 u0 u3 p
 have u14:=t fun p=>o603 g u6 u2 p a0
 have u15:=t fun p=>o1379 g u4 u5 p u8
 have u16:=f fun p=>o353 g a1 p u11
 have u17:=f fun p=>o574 g p u13 a2
 have u18:=t fun p=>r166 g p u14 u16 a2
 have u19:=f fun p=>o231 g p u15 u17
 have u20:=f fun p=>o354 g a1 p u18
 have u21:=f fun p=>o366 g u9 p u18
 have u22:=f fun p=>r167 g p u20 u19 u7
 have u23:=t fun p=>o598 g u6 u2 u22 p
 have u24:=t fun p=>o600 g u6 u2 u22 p
 have u25:=f fun p=>o1191 g u23 p u21 u17
 have u26:=t fun p=>o1273 g u24 p u10 u12
 have u27:=t fun p=>o690 g p u25 u10 u12
 have u28:=f fun p=>o1119 g p u26 u20 u17
 o899 g u27 u6 u2 u28
private lemma r169 (g:Ctx):T g 3 6 9→T g 11 12 13→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>r96 g p a1
 have u7:=f fun p=>r157 g p a1
 have u8:=t fun p=>r165 g p a1
 have u9:=f fun p=>o409 g p a0 u2
 have u10:=f fun p=>o509 g a0 u2 p
 have u11:=f fun p=>o496 g p u5 u2
 have u12:=t fun p=>o1370 g u5 u2 p u4
 have u13:=f fun p=>o1448 g u5 p
 have u14:=t fun p=>o120 g u8 a0 p
 have u15:=f fun p=>o485 g u8 p u2
 have u16:=f fun p=>o866 g p u7 u3 u9
 have u17:=t fun p=>o602 g u7 u3 p u11
 have u18:=f fun p=>o32 g u16 u15 p
 have u19:=t fun p=>o685 g u16 p u0 u1
 have u20:=f fun p=>o400 g u17 p u12
 have u21:=t fun p=>o690 g u18 p u10 u13
 have u22:=f fun p=>o480 g u8 u19 p
 r19 g u14 u6 u22 a1 u17 u20 u21
private lemma r170 (g:Ctx):T g 11 12 13→False:=
 fun a0=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>r96 g p a0
 have u7:=f fun p=>r157 g p a0
 have u8:=t fun p=>r165 g p a0
 have u9:=f fun p=>r169 g p a0
 have u10:=f fun p=>o453 g p u5 u2
 have u11:=f fun p=>o496 g p u5 u2
 have u12:=f fun p=>o544 g u5 u2 p
 have u13:=t fun p=>o1370 g u5 u2 p u4
 have u14:=f fun p=>o1448 g u5 p
 have u15:=f fun p=>o485 g u8 p u2
 have u16:=t fun p=>o603 g u7 u3 p u9
 have u17:=f fun p=>r168 g u9 p a0
 have u18:=t fun p=>o602 g u7 u3 p u11
 have u19:=f fun p=>o864 g p u7 u17 u10
 have u20:=f fun p=>o867 g p u7 u17 u10
 have u21:=f fun p=>o400 g u18 p u13
 have u22:=t fun p=>o676 g u19 p u0 u1
 have u23:=f fun p=>o32 g u20 u15 p
 have u24:=t fun p=>o685 g u20 p u0 u1
 have u25:=f fun p=>o405 g u16 u22 p
 have u26:=t fun p=>o690 g u23 p u12 u14
 have u27:=f fun p=>o390 g p u8 u24
 have u28:=f fun p=>r19 g p u6 u25 a0 u18 u21 u26
 o598 g u7 u3 u27 u28
private lemma r171 (g:Ctx):F g 3 6 9→T g 3 4 15→F g 6 7 10→T g 2 3 7→T g 1 3 7→T g 3 4 9→F g 3 5 7→T g 3 4 14→False:=
 fun a0 a1 a2 _a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>r22 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>o543 g u4 u2 p
 have u9:=t fun p=>o838 g p u8 u7 u1
 have u10:=f fun p=>o1433 g p u8 u7 u1
 have u11:=f fun p=>o1434 g p u8 u7 u1
 have u12:=t fun p=>o1193 g a5 u9 p u3
 have u13:=t fun p=>o1268 g a7 a0 p u10
 have u14:=t fun p=>o1269 g a7 a0 p u11
 have u15:=f fun p=>o371 g a4 u12 p
 have u16:=f fun p=>o540 g u4 u13 p
 have u17:=t fun p=>o1393 g u5 u0 u15 p
 have u18:=t fun p=>o1398 g u14 u0 u15 p
 have u19:=t fun p=>o196 g p u16 u9
 have u20:=t fun p=>o851 g u16 p u7 u1
 have u21:=f fun p=>o594 g u18 p u6
 have u22:=t fun p=>o1172 g a5 u19 a6 p
 have u23:=f fun p=>o561 g u22 p u20
 have u24:=t fun p=>o1194 g a5 u9 p u23
 have u25:=f fun p=>o373 g a4 u24 p
 have u26:=f fun p=>o374 g a4 u24 p
 have u27:=t fun p=>o845 g a2 u25 p u1
 have u28:=f fun p=>o1403 g p a2 u26 u21
 have u29:=f fun p=>o592 g u17 u27 p
 have u30:=t fun p=>o1294 g a1 a0 u28 p
 o1438 g u30 u8 u7 u29
private lemma r172 (g:Ctx):F g 0 1 2→F g 4 6 9→F g 6 7 10→F g 2 3 4→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>r22 g p
 have u8:=f fun p=>r170 g p
 have u9:=f fun p=>o1 g a0 u3 p
 have u10:=t fun p=>o598 g a0 u3 a3 p
 have u11:=t fun p=>o600 g a0 u3 a3 p
 have u12:=t fun p=>o601 g a0 u3 a3 p
 have u13:=f fun p=>o247 g u0 u4 p
 have u14:=f fun p=>o496 g p u5 u2
 have u15:=f fun p=>o543 g u5 u2 p
 have u16:=t fun p=>o1370 g u5 u2 p u4
 have u17:=f fun p=>o1448 g u5 p
 have u18:=t fun p=>o846 g u13 p u8 u1
 have u19:=t fun p=>o602 g a0 u3 p u14
 have u20:=t fun p=>o694 g p u15 u8 u1
 have u21:=t fun p=>o838 g p u15 u8 u1
 have u22:=f fun p=>o1433 g p u15 u8 u1
 have u23:=t fun p=>o841 g u0 u4 p u17
 have u24:=f fun p=>o400 g u19 p u16
 have u25:=t fun p=>o947 g u20 p u0 u4
 have u26:=t fun p=>o1193 g u10 u21 p u4
 have u27:=t fun p=>o880 g u25 a0 u3 p
 have u28:=f fun p=>o413 g u27 u26 p
 have u29:=f fun p=>o419 g u27 p u18
 have u30:=t fun p=>o1390 g u2 u0 u28 p
 have u31:=t fun p=>o1393 g u6 u0 u28 p
 have u32:=t fun p=>o937 g u20 u9 p u29
 have u33:=t fun p=>o277 g u30 u23 p
 have u34:=t fun p=>r171 g p u12 a2 u27 u32 u10 u24 u11
 have u35:=f fun p=>o594 g u33 p u7
 have u36:=f fun p=>o409 g p u34 u2
 have u37:=f fun p=>o866 g p a0 u3 u36
 have u38:=t fun p=>o686 g u37 a1 p u22
 have u39:=f fun p=>o507 g u34 u38 p
 have u40:=t fun p=>o1176 g u34 u38 u24 p
 have u41:=t fun p=>o851 g u39 p u8 u1
 have u42:=f fun p=>o561 g u40 p u41
 have u43:=t fun p=>o1194 g u10 u21 p u42
 have u44:=f fun p=>o373 g u32 u43 p
 have u45:=f fun p=>o374 g u32 u43 p
 have u46:=t fun p=>o845 g a2 u44 p u1
 have u47:=f fun p=>o1403 g p a2 u45 u35
 have u48:=f fun p=>o592 g u31 u46 p
 have u49:=t fun p=>o688 g u37 a1 u47 p
 o1438 g u49 u15 u8 u48
private lemma r173 (g:Ctx):T g 2 3 7→F g 9 14 15→F g 4 6 9→F g 2 5 7→T g 0 1 2→F g 6 7 10→T g 3 7 10→T g 10 11 12→T g 3 7 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>r22 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>o417 g a0 a6 p
 have u9:=f fun p=>o418 g a0 a6 p
 have u10:=f fun p=>o413 g a0 a8 p
 have u11:=f fun p=>o543 g u4 u2 p
 have u12:=t fun p=>o845 g a5 u8 p u1
 have u13:=t fun p=>o1390 g u2 u0 u10 p
 have u14:=t fun p=>o1393 g u5 u0 u10 p
 have u15:=t fun p=>o838 g p u11 u7 u1
 have u16:=f fun p=>o571 g p u13 a7
 have u17:=t fun p=>o279 g u14 u12 p
 have u18:=t fun p=>o1313 g u15 p u0 u3
 have u19:=t fun p=>o1098 g a0 a6 p u16
 have u20:=f fun p=>o594 g u17 p u6
 have u21:=f fun p=>o295 g a4 p u19
 have u22:=f fun p=>o1403 g p a5 u9 u20
 have u23:=f fun p=>o962 g p u18 u21 a3
 o767 g u23 a2 u22 a1
private lemma r174 (g:Ctx):T g 8 10 11→F g 2 3 7→F g 7 10 11→T g 0 1 4→T g 2 3 5→T g 6 9 14→F g 6 7 10→T g 3 6 9→T g 6 9 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=t fun p=>r22 g p
 have u7:=f fun p=>r170 g p
 have u8:=t fun p=>o1402 g a5 a6 a2 p
 have u9:=f fun p=>o508 g a7 u2 p
 have u10:=f fun p=>o266 g p a0 u3
 have u11:=f fun p=>o573 g p a0 u8
 have u12:=t fun p=>o1427 g a0 u8 p u1
 have u13:=t fun p=>o781 g p u9 u7 u1
 have u14:=t fun p=>o1393 g u4 u0 u10 p
 have u15:=t fun p=>o1177 g a7 a8 p u11
 have u16:=t fun p=>o278 g u14 u12 p
 have u17:=f fun p=>o316 g p a4 u15
 have u18:=f fun p=>o594 g u16 p u6
 have u19:=f fun p=>o869 g a3 p u17 a1
 have u20:=t fun p=>o1403 g a5 a6 p u18
 have u21:=t fun p=>o1061 g u13 u19 p a2
 o446 g u5 u21 u20
private lemma r175 (g:Ctx):F g 9 14 15→F g 7 10 11→T g 3 6 9→T g 2 3 5→T g 6 9 10→T g 3 4 6→F g 2 5 7→T g 3 7 10→T g 3 7 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1451 g p
 have u6:=t fun p=>r22 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>o408 g p a2 a4
 have u9:=f fun p=>o484 g a5 p a4
 have u10:=f fun p=>o508 g a2 u2 p
 have u11:=f fun p=>o247 g u0 u4 p
 have u12:=t fun p=>o850 g a1 p u7 u1
 have u13:=f fun p=>o71 g p a5 u8
 have u14:=t fun p=>o694 g p u10 u7 u1
 have u15:=t fun p=>o781 g p u10 u7 u1
 have u16:=t fun p=>o838 g p u10 u7 u1
 have u17:=f fun p=>o1434 g p u10 u7 u1
 have u18:=f fun p=>o246 g u11 u4 p
 have u19:=t fun p=>o1313 g u16 p u0 u4
 have u20:=f fun p=>o480 g a5 u19 p
 have u21:=t fun p=>r172 g p u9 u20 u13
 have u22:=f fun p=>r173 g p a0 u9 a6 u21 u20 a7 u12 a8
 have u23:=f fun p=>o41 g u3 u22 p
 have u24:=f fun p=>o961 g p u19 u3 u22
 have u25:=t fun p=>o1048 g u15 u23 p u4
 have u26:=t fun p=>o766 g u24 u9 p u17
 have u27:=t fun p=>o767 g u24 u9 p a0
 have u28:=t fun p=>o1058 g u15 u24 p u18
 have u29:=t fun p=>o1412 g u27 p u7 u1
 have u30:=f fun p=>o483 g a5 u28 p
 have u31:=f fun p=>o488 g a5 p u29
 have u32:=t fun p=>o938 g u14 p u24 u31
 have u33:=f fun p=>r174 g p u22 a1 u32 a3 u27 u20 a2 a4
 have u34:=t fun p=>o1390 g u2 u0 p u33
 have u35:=f fun p=>o439 g u5 p u34
 have u36:=f fun p=>o473 g u25 u34 p
 have u37:=t fun p=>o1060 g u15 p u35 u4
 have u38:=t fun p=>o1407 g u27 u30 u36 p
 have u39:=t fun p=>o869 g u32 u37 p u22
 have u40:=f fun p=>o578 g p u38 u6
 have u41:=f fun p=>o317 g u39 a3 p
 o1263 g a2 u26 u41 u40
private lemma r176 (g:Ctx):T g 7 8 10→F g 2 3 7→T g 3 6 9→T g 2 3 5→T g 0 1 4→T g 12 13 15→F g 6 8 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1441 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>o508 g a2 u2 p
 have u9:=t fun p=>o725 g u3 a1 p u0
 have u10:=f fun p=>o511 g a2 u5 p
 have u11:=f fun p=>o439 g u6 p a0
 have u12:=t fun p=>o781 g p u8 u7 u1
 have u13:=t fun p=>o838 g p u8 u7 u1
 have u14:=f fun p=>o514 g u9 a0 p
 have u15:=f fun p=>o1307 g p u2 u11 u4
 have u16:=t fun p=>o1060 g u12 p u11 u4
 have u17:=f fun p=>o309 g a4 p u13
 have u18:=t fun p=>o848 g a6 u14 p u1
 have u19:=t fun p=>o121 g p u15 a2
 have u20:=t fun p=>o869 g a4 u16 p a1
 have u21:=t fun p=>o775 g u17 p u10 u1
 have u22:=f fun p=>o577 g p u18 a5
 have u23:=f fun p=>o317 g u20 a3 p
 o1228 g u19 u21 u23 u22
private lemma r177 (g:Ctx):F g 2 3 7→F g 7 10 11→T g 2 3 5→T g 3 6 9→T g 6 9 10→T g 12 13 15→T g 3 4 6→F g 6 9 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>r170 g p
 have u9:=f fun p=>o77 g a2 p a0
 have u10:=f fun p=>o484 g a6 p a4
 have u11:=f fun p=>o508 g a3 u3 p
 have u12:=f fun p=>o510 g a3 u3 p
 have u13:=t fun p=>o1205 g a3 u3 p a1
 have u14:=t fun p=>o725 g u4 a0 p u1
 have u15:=f fun p=>o247 g u0 u5 p
 have u16:=f fun p=>o956 g p u7 u4 a0
 have u17:=t fun p=>o850 g a1 p u8 u2
 have u18:=t fun p=>o781 g p u11 u8 u2
 have u19:=t fun p=>o838 g p u11 u8 u2
 have u20:=t fun p=>r175 g p a1 a3 a2 a4 a6 u9 u13 u14
 have u21:=f fun p=>o246 g u15 u5 p
 have u22:=f fun p=>o253 g u15 a1 p
 have u23:=t fun p=>o729 g u16 p u10 a7
 have u24:=t fun p=>o1313 g u19 p u0 u5
 have u25:=t fun p=>o281 g u12 p u20
 have u26:=f fun p=>o428 g u23 u24 p
 have u27:=f fun p=>o961 g p u24 u4 a0
 have u28:=t fun p=>o632 g p u27 u10 a7
 have u29:=t fun p=>o1058 g u18 u27 p u21
 have u30:=t fun p=>o1059 g u18 u27 p u22
 have u31:=f fun p=>o430 g u23 u29 p
 have u32:=f fun p=>r176 g p a0 a3 a2 u28 a5 u31
 have u33:=t fun p=>o1390 g u3 u0 u32 p
 have u34:=t fun p=>o1393 g u6 u0 u32 p
 have u35:=f fun p=>o571 g p u33 u17
 have u36:=f fun p=>o591 g u33 p u25
 have u37:=f fun p=>o592 g u34 p a5
 have u38:=t fun p=>o1170 g a6 u30 p u35
 have u39:=t fun p=>o845 g u26 p u37 u2
 have u40:=f fun p=>o316 g p a2 u38
 have u41:=f fun p=>o445 g u7 p u39
 have u42:=f fun p=>o869 g u28 p u40 a0
 o772 g u42 u41 a1 u36
private lemma r178 (g:Ctx):T g 6 9 10→F g 3 5 7→T g 3 4 6→T g 3 4 9→T g 3 6 9→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1450 g p
 have u6:=f fun p=>r170 g p
 have u7:=f fun p=>o507 g a4 a0 p
 have u8:=t fun p=>o1176 g a4 a0 a1 p
 have u9:=f fun p=>o508 g a4 u2 p
 have u10:=t fun p=>o1202 g a4 u2 a1 p
 have u11:=f fun p=>o247 g u0 u4 p
 have u12:=t fun p=>o1204 g a4 u2 p u4
 have u13:=t fun p=>o851 g u7 p u6 u1
 have u14:=t fun p=>o781 g p u9 u6 u1
 have u15:=t fun p=>o838 g p u9 u6 u1
 have u16:=t fun p=>o846 g u11 p u6 u1
 have u17:=f fun p=>o561 g u8 p u13
 have u18:=t fun p=>o1063 g u14 p u0 u4
 have u19:=t fun p=>o1313 g u15 p u0 u4
 have u20:=f fun p=>o462 g p u10 u16
 have u21:=t fun p=>o1194 g a3 u15 p u17
 have u22:=t fun p=>o964 g u18 u3 p a1
 have u23:=f fun p=>o480 g a2 u19 p
 have u24:=t fun p=>r175 g p u17 a4 u22 a0 a2 u20 u21 u12
 have u25:=f fun p=>o512 g a4 p u24
 have u26:=t fun p=>o1438 g u24 u9 u6 p
 have u27:=t fun p=>r177 g p u17 u22 a4 a0 u26 a2 u25
 have u28:=f fun p=>o413 g u27 u12 p
 have u29:=f fun p=>o417 g u27 u21 p
 have u30:=t fun p=>o1393 g u5 u0 u28 p
 have u31:=t fun p=>o845 g u23 u29 p u1
 o592 g u30 u31 u26
private lemma r179 (g:Ctx):F g 3 5 7→T g 3 6 9→T g 3 4 9→T g 3 4 6→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1443 g p
 have u3:=f fun p=>o1444 g p
 have u4:=t fun p=>o1445 g p
 have u5:=f fun p=>o1446 g p
 have u6:=f fun p=>o1447 g p
 have u7:=t fun p=>o1450 g p
 have u8:=f fun p=>r170 g p
 have u9:=f fun p=>r178 g p a0 a3 a2 a1
 have u10:=f fun p=>o243 g u0 u1 p
 have u11:=f fun p=>o370 g p a1 u4
 have u12:=f fun p=>o409 g p a1 u4
 have u13:=f fun p=>o485 g a3 p u4
 have u14:=f fun p=>o508 g a1 u4 p
 have u15:=t fun p=>o1202 g a1 u4 a0 p
 have u16:=f fun p=>o247 g u0 u6 p
 have u17:=t fun p=>o1204 g a1 u4 p u6
 have u18:=t fun p=>o256 g u9 p u4
 have u19:=f fun p=>o250 g u10 u9 p
 have u20:=f fun p=>o39 g u5 u11 p
 have u21:=f fun p=>o71 g p a3 u12
 have u22:=t fun p=>o838 g p u14 u8 u3
 have u23:=f fun p=>o1433 g p u14 u8 u3
 have u24:=t fun p=>o846 g u16 p u8 u3
 have u25:=f fun p=>o585 g u2 u18 p
 have u26:=t fun p=>r172 g p u13 u19 u21
 have u27:=t fun p=>o1313 g u22 p u0 u6
 have u28:=t fun p=>o740 g u20 p u9 u23
 have u29:=t fun p=>o764 g p u13 u9 u23
 have u30:=t fun p=>o831 g u13 u9 u23 p
 have u31:=f fun p=>o462 g p u15 u24
 have u32:=t fun p=>o961 g u29 u27 u5 p
 have u33:=t fun p=>o1439 g u30 u25 u8 p
 have u34:=t fun p=>o962 g u29 u27 p u31
 have u35:=f fun p=>o414 g u32 u17 p
 have u36:=f fun p=>o295 g u26 u34 p
 have u37:=t fun p=>o842 g u0 u35 p u3
 have u38:=t fun p=>o1152 g u28 u7 u36 p
 o575 g u38 u37 u33
private lemma r180 (g:Ctx):F g 0 1 4→F g 1 4 6→T g 3 4 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=t fun p=>o1449 g p
 have u3:=f fun p=>r170 g p
 have u4:=f fun p=>o485 g a2 p u1
 have u5:=f fun p=>o543 g u2 u1 p
 have u6:=t fun p=>o632 g a0 a1 u4 p
 have u7:=t fun p=>o694 g p u5 u3 u0
 have u8:=t fun p=>o1412 g u6 p u3 u0
 have u9:=t fun p=>o938 g u7 a0 a1 p
 o488 g a2 u9 u8
private lemma r181 (g:Ctx):T g 3 5 7→T g 3 7 8→T g 3 4 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>r22 g p
 have u8:=f fun p=>r170 g p
 have u9:=f fun p=>o485 g a2 p u2
 have u10:=f fun p=>o247 g u0 u4 p
 have u11:=f fun p=>o496 g p u5 u2
 have u12:=f fun p=>o543 g u5 u2 p
 have u13:=t fun p=>o1370 g u5 u2 p u4
 have u14:=f fun p=>o1448 g u5 p
 have u15:=t fun p=>o846 g u10 p u8 u1
 have u16:=t fun p=>o114 g p u11 a2
 have u17:=t fun p=>o694 g p u12 u8 u1
 have u18:=t fun p=>o781 g p u12 u8 u1
 have u19:=f fun p=>o1433 g p u12 u8 u1
 have u20:=f fun p=>o365 g p a0 u13
 have u21:=f fun p=>o400 g p a0 u13
 have u22:=f fun p=>o497 g a0 u13 p
 have u23:=t fun p=>o841 g u0 u4 p u14
 have u24:=f fun p=>o502 g a0 p u15
 have u25:=f fun p=>o478 g u16 p u13
 have u26:=f fun p=>o38 g u3 u20 p
 have u27:=f fun p=>o955 g p u3 u21 u11
 have u28:=f fun p=>o245 g u0 u22 p
 have u29:=t fun p=>o1390 g u2 u0 u22 p
 have u30:=t fun p=>o1393 g u6 u0 u22 p
 have u31:=t fun p=>o945 g u17 p u25 u24
 have u32:=t fun p=>o1056 g u18 p u25 u24
 have u33:=t fun p=>o1044 g u18 u26 p u24
 have u34:=t fun p=>o764 g u27 u9 p u19
 have u35:=t fun p=>r180 g p u27 a2
 have u36:=t fun p=>o277 g u29 u23 p
 have u37:=f fun p=>o540 g u5 u34 p
 have u38:=t fun p=>o9 g u35 u31 p
 have u39:=t fun p=>o856 g u35 u32 p u21
 have u40:=f fun p=>o594 g u36 p u7
 have u41:=t fun p=>o67 g p u37 u18
 have u42:=t fun p=>o851 g u37 p u8 u1
 have u43:=f fun p=>o310 g u38 p u13
 have u44:=f fun p=>o320 g u39 p a1
 have u45:=t fun p=>o1007 g u41 u3 u44 p
 have u46:=f fun p=>o515 g u45 p u42
 have u47:=t fun p=>o1062 g u18 u43 p u46
 have u48:=f fun p=>o460 g u33 u47 p
 have u49:=f fun p=>o461 g u33 u47 p
 have u50:=t fun p=>o845 g u28 u48 p u1
 have u51:=f fun p=>o1403 g p u28 u49 u40
 have u52:=f fun p=>o592 g u30 u50 p
 have u53:=t fun p=>o767 g u27 u9 u51 p
 o1438 g u53 u12 u8 u52
private lemma r182 (g:Ctx):F g 7 8 10→F g 7 10 11→F g 2 3 7→T g 0 1 4→T g 2 3 5→T g 6 9 14→F g 6 7 10→T g 4 9 10→T g 3 4 9→T g 10 11 12→T g 6 9 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1451 g p
 have u5:=t fun p=>r22 g p
 have u6:=f fun p=>r170 g p
 have u7:=t fun p=>o1398 g a10 u0 a0 p
 have u8:=t fun p=>o1390 g u2 u0 a0 p
 have u9:=f fun p=>o543 g u3 u2 p
 have u10:=f fun p=>o594 g u7 p u5
 have u11:=f fun p=>o571 g p u8 a9
 have u12:=t fun p=>o781 g p u9 u6 u1
 have u13:=t fun p=>o1403 g a5 a6 p u10
 have u14:=t fun p=>o1173 g a8 a7 p u11
 have u15:=f fun p=>o446 g u4 p u13
 have u16:=f fun p=>o316 g p a4 u14
 have u17:=t fun p=>o1061 g u12 p u15 a1
 o869 g a3 u17 u16 a2
private lemma r183 (g:Ctx):F g 2 3 7→T g 3 4 9→T g 3 4 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r22 g p
 have u9:=f fun p=>r170 g p
 have u10:=t fun p=>o1167 g a1 p u0 u1
 have u11:=f fun p=>o41 g u4 a0 p
 have u12:=t fun p=>o725 g u4 a0 p u1
 have u13:=f fun p=>o247 g u0 u5 p
 have u14:=f fun p=>o543 g u6 u3 p
 have u15:=f fun p=>o1448 g u6 p
 have u16:=f fun p=>o84 g p u10 a0
 have u17:=f fun p=>r181 g p u12 a2
 have u18:=f fun p=>o246 g u13 u5 p
 have u19:=t fun p=>o781 g p u14 u9 u2
 have u20:=t fun p=>o838 g p u14 u9 u2
 have u21:=f fun p=>r179 g u17 p a1 a2
 have u22:=t fun p=>o1038 g u19 u4 u16 p
 have u23:=t fun p=>o1048 g u19 u11 p u5
 have u24:=t fun p=>o1063 g u19 p u0 u5
 have u25:=t fun p=>o1313 g u20 p u0 u5
 have u26:=t fun p=>o719 g u4 u16 u21 p
 have u27:=t fun p=>o720 g u4 u16 u21 p
 have u28:=t fun p=>o721 g u4 u16 u21 p
 have u29:=t fun p=>o964 g u24 u4 p u17
 have u30:=f fun p=>o480 g a2 u25 p
 have u31:=f fun p=>o961 g p u25 u4 a0
 have u32:=f fun p=>o540 g u6 u26 p
 have u33:=t fun p=>o1412 g u28 p u9 u2
 have u34:=t fun p=>o1058 g u19 u31 p u18
 have u35:=t fun p=>r180 g p u31 a2
 have u36:=t fun p=>o67 g p u32 u19
 have u37:=t fun p=>o196 g p u32 u20
 have u38:=t fun p=>o851 g u32 p u9 u2
 have u39:=f fun p=>o488 g a2 p u33
 have u40:=f fun p=>o483 g a2 u34 p
 have u41:=t fun p=>o1007 g u36 u4 a0 p
 have u42:=t fun p=>o771 g u31 u39 p u15
 have u43:=f fun p=>o515 g u41 p u38
 have u44:=t fun p=>r182 g p u43 a0 u35 u29 u28 u30 u37 a1 u38 u27
 have u45:=f fun p=>o439 g u7 p u44
 have u46:=f fun p=>o473 g u23 u44 p
 have u47:=t fun p=>o1060 g u19 p u45 u5
 have u48:=t fun p=>o1407 g u28 u40 u46 p
 have u49:=t fun p=>o869 g u35 u47 p a0
 have u50:=f fun p=>o578 g p u48 u8
 have u51:=f fun p=>o317 g u49 u29 p
 o1266 g u22 u42 u51 u50
private lemma r184 (g:Ctx):T g 10 11 12→T g 2 3 7→F g 4 6 9→T g 0 1 2→F g 6 7 10→T g 3 4 9→F g 3 5 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>o585 g u1 p a0
 have u9:=f fun p=>o247 g u0 u4 p
 have u10:=f fun p=>o543 g u5 u3 p
 have u11:=t fun p=>o846 g u9 p u7 u2
 have u12:=t fun p=>o838 g p u10 u7 u2
 have u13:=t fun p=>o196 g p u8 u12
 have u14:=t fun p=>o1190 g a5 u12 a6 p
 have u15:=t fun p=>o1193 g a5 u12 p u4
 have u16:=t fun p=>o1172 g a5 u13 a6 p
 have u17:=f fun p=>o462 g p u14 u11
 have u18:=f fun p=>o413 g a1 u15 p
 have u19:=f fun p=>o561 g u16 p a0
 have u20:=t fun p=>o1393 g u6 u0 u18 p
 have u21:=t fun p=>o1194 g a5 u12 p u19
 have u22:=f fun p=>o417 g a1 u21 p
 have u23:=t fun p=>r173 g a1 p a2 u17 a3 a4 u21 a0 u15
 have u24:=t fun p=>o845 g a4 u22 p u2
 have u25:=t fun p=>o1438 g u23 u10 u7 p
 o592 g u20 u24 u25
private lemma r185 (g:Ctx):T g 3 4 9→T g 3 4 6→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=f fun p=>r170 g p
 have u8:=t fun p=>r183 g p a0 a1
 have u9:=t fun p=>o1167 g a0 p u0 u1
 have u10:=f fun p=>o485 g a1 p u3
 have u11:=f fun p=>o247 g u0 u4 p
 have u12:=f fun p=>o543 g u5 u3 p
 have u13:=t fun p=>o83 g u8 u9 p
 have u14:=t fun p=>o846 g u11 p u7 u2
 have u15:=t fun p=>o838 g p u12 u7 u2
 have u16:=f fun p=>o1433 g p u12 u7 u2
 have u17:=f fun p=>o399 g p a0 u15
 have u18:=t fun p=>o1193 g a0 u15 p u4
 have u19:=t fun p=>o1313 g u15 p u0 u4
 have u20:=f fun p=>o414 g u8 u18 p
 have u21:=f fun p=>r181 g p u18 a1
 have u22:=f fun p=>o480 g a1 u19 p
 have u23:=t fun p=>o842 g u0 u20 p u2
 have u24:=t fun p=>o1190 g a0 u15 u21 p
 have u25:=f fun p=>r179 g u21 p a0 a1
 have u26:=t fun p=>r172 g p u10 u22 u17
 have u27:=f fun p=>o462 g p u24 u14
 have u28:=f fun p=>o297 g u26 p u13
 have u29:=f fun p=>r184 g p u8 u10 u26 u22 a0 u21
 have u30:=t fun p=>o851 g p u29 u7 u2
 have u31:=f fun p=>o540 g u5 p u30
 have u32:=t fun p=>o740 g u28 p u31 u16
 have u33:=t fun p=>o751 g p u25 u31 u16
 have u34:=t fun p=>o814 g u25 u31 u16 p
 have u35:=t fun p=>o959 g u33 u9 p u27
 have u36:=t fun p=>o1439 g u34 u29 u7 p
 have u37:=f fun p=>o295 g u26 u35 p
 have u38:=f fun p=>o575 g p u23 u36
 o1152 g u32 u6 u37 u38
private lemma r186 (g:Ctx):T g 7 10 11→F g 3 5 7→T g 2 3 7→T g 3 4 6→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1442 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r22 g p
 have u9:=f fun p=>r170 g p
 have u10:=f fun p=>r185 g p a3
 have u11:=f fun p=>o131 g p u1 a1
 have u12:=f fun p=>o485 g a3 p u3
 have u13:=t fun p=>o265 g u5 p a0
 have u14:=f fun p=>o543 g u6 u3 p
 have u15:=f fun p=>o545 g u6 u3 p
 have u16:=t fun p=>o1370 g u6 u3 p u5
 have u17:=f fun p=>o1448 g u6 p
 have u18:=f fun p=>o444 g u7 p a0
 have u19:=f fun p=>o120 g a3 p u10
 have u20:=t fun p=>o114 g p u11 a3
 have u21:=t fun p=>o781 g p u14 u9 u2
 have u22:=t fun p=>o789 g p u14 u9 u2
 have u23:=t fun p=>o806 g u10 p u14 u9
 have u24:=f fun p=>o1433 g p u14 u9 u2
 have u25:=t fun p=>o841 g u0 u5 p u17
 have u26:=f fun p=>o478 g u20 p u16
 have u27:=t fun p=>o1138 g u22 p u0 u5
 have u28:=t fun p=>o1313 g u23 p u0 u5
 have u29:=t fun p=>o277 g u13 u25 p
 have u30:=f fun p=>o162 g u26 u18 p
 have u31:=f fun p=>o332 g p a3 u28
 have u32:=f fun p=>o390 g p a3 u28
 have u33:=f fun p=>o594 g u29 p u8
 have u34:=t fun p=>o671 g u31 u10 p u24
 have u35:=f fun p=>o73 g u32 u10 p
 have u36:=t fun p=>o598 g p u4 u32 u10
 have u37:=t fun p=>o709 g u4 u32 u10 p
 have u38:=t fun p=>o1037 g u21 u4 u32 p
 have u39:=t fun p=>o165 g u30 p u34
 have u40:=f fun p=>o85 g u35 u19 p
 have u41:=f fun p=>o297 g u36 p u27
 have u42:=t fun p=>o1349 g u37 u12 p u24
 have u43:=t fun p=>o1358 g u37 p u9 u2
 have u44:=t fun p=>o206 g u6 u39 p
 have u45:=f fun p=>o540 g u6 u42 p
 have u46:=t fun p=>o1235 g u38 u43 a1 p
 have u47:=t fun p=>o851 g u45 p u9 u2
 have u48:=f fun p=>o549 g u44 p u47
 have u49:=f fun p=>o561 g p a0 u47
 have u50:=t fun p=>o1047 g u21 u41 p u48
 have u51:=f fun p=>o1169 g a3 p a1 u49
 have u52:=t fun p=>o1059 g u21 p u51 u48
 have u53:=t fun p=>o1350 g u37 u51 u48 p
 have u54:=t fun p=>o1351 g u37 u51 p u33
 have u55:=f fun p=>o582 g a0 u53 p
 have u56:=t fun p=>o1422 g a0 u53 p u2
 have u57:=t fun p=>o1427 g u13 u53 p u2
 have u58:=f fun p=>o328 g p u50 u54
 have u59:=f fun p=>o281 g u15 u55 p
 have u60:=f fun p=>o464 g p u46 u56
 have u61:=f fun p=>o558 g u16 p u57
 have u62:=t fun p=>o666 g u58 u40 p u59
 have u63:=t fun p=>o962 g u52 u28 p u60
 have u64:=t fun p=>o1238 g u38 u43 p u61
 have u65:=f fun p=>o295 g u36 u63 p
 have u66:=f fun p=>o415 g a2 u64 p
 have u67:=t fun p=>o1162 g u50 u54 u65 p
 have u68:=t fun p=>o1401 g u62 u0 u66 p
 o576 g u67 u68 u8
private lemma r187 (g:Ctx):T g 3 7 8→F g 2 5 7→F g 4 6 11→T g 0 1 2→F g 1 3 4→T g 7 12 13→F g 7 10 11→T g 3 4 11→T g 4 11 12→T g 6 9 14→F g 4 6 9→F g 6 7 10→T g 2 3 7→T g 10 11 12→False:=
 fun a0 a1 a2 a3 _a4 _a5 a6 a7 a8 a9 a10 a11 a12 a13=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>r22 g p
 have u5:=f fun p=>r170 g p
 have u6:=f fun p=>o335 g p a7 a8
 have u7:=t fun p=>o89 g a12 a0 p
 have u8:=f fun p=>o414 g a12 a0 p
 have u9:=f fun p=>o415 g a12 a0 p
 have u10:=f fun p=>o543 g u3 u2 p
 have u11:=f fun p=>o548 g u3 a9 p
 have u12:=t fun p=>o1382 g u3 a9 p u1
 have u13:=t fun p=>o88 g u7 a0 p
 have u14:=t fun p=>o1335 g a8 p u0 u8
 have u15:=t fun p=>o1401 g a9 u0 u9 p
 have u16:=t fun p=>o694 g p u10 u5 u1
 have u17:=t fun p=>o781 g p u10 u5 u1
 have u18:=f fun p=>r173 g a12 u11 a10 a1 a3 a11 p a13 a0
 have u19:=f fun p=>o298 g a3 p u13
 have u20:=f fun p=>o576 g p u15 u4
 have u21:=t fun p=>o1055 g u17 p u18 a6
 have u22:=t fun p=>o1239 g a7 a8 u18 p
 have u23:=t fun p=>o1049 g u17 u19 p a6
 have u24:=f fun p=>o236 g p u12 u20
 have u25:=f fun p=>o306 g p u21 a0
 have u26:=t fun p=>o1154 g u23 u22 p u24
 have u27:=f fun p=>o5 g u25 u6 p
 have u28:=f fun p=>o295 g a3 p u26
 have u29:=t fun p=>o938 g u16 u27 p a2
 o962 g u29 u14 u28 a1
private lemma r188 (g:Ctx):T g 6 9 14→F g 7 10 11→T g 2 3 7→T g 3 4 6→T g 5 7 12→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>r22 g p
 have u8:=f fun p=>r170 g p
 have u9:=f fun p=>o486 g a3 p a0
 have u10:=f fun p=>r185 g p a3
 have u11:=t fun p=>o1399 g a0 u0 u1 p
 have u12:=f fun p=>o247 g u0 u5 p
 have u13:=f fun p=>o543 g u6 u3 p
 have u14:=f fun p=>o548 g u6 a0 p
 have u15:=t fun p=>o1370 g u6 u3 p u5
 have u16:=t fun p=>o1371 g u6 u3 p a1
 have u17:=t fun p=>o850 g a1 p u8 u2
 have u18:=t fun p=>o1412 g a0 p u8 u2
 have u19:=f fun p=>o246 g u12 u5 p
 have u20:=t fun p=>o694 g p u13 u8 u2
 have u21:=t fun p=>o781 g p u13 u8 u2
 have u22:=t fun p=>o789 g p u13 u8 u2
 have u23:=t fun p=>o806 g u10 p u13 u8
 have u24:=f fun p=>o488 g a3 p u18
 have u25:=t fun p=>o1138 g u22 p u0 u5
 have u26:=t fun p=>o1313 g u23 p u0 u5
 have u27:=f fun p=>o170 g u24 u19 p
 have u28:=f fun p=>o332 g p a3 u26
 have u29:=f fun p=>o362 g p a3 u26
 have u30:=f fun p=>o390 g p a3 u26
 have u31:=f fun p=>o480 g a3 u26 p
 have u32:=f fun p=>o481 g a3 u26 p
 have u33:=t fun p=>o673 g u28 u10 p u14
 have u34:=t fun p=>o942 g u20 u28 p u27
 have u35:=f fun p=>o35 g u4 u29 p
 have u36:=t fun p=>o598 g p u4 u30 u10
 have u37:=t fun p=>o1037 g u21 u4 u30 p
 have u38:=t fun p=>o1402 g a0 u31 a1 p
 have u39:=t fun p=>o1406 g a0 u32 p u2
 have u40:=t fun p=>o1358 g u33 p u8 u2
 have u41:=t fun p=>o1041 g u21 u35 p u24
 have u42:=f fun p=>o297 g u36 p u25
 have u43:=f fun p=>o464 g p a4 u39
 have u44:=t fun p=>o1046 g u21 u42 p u19
 have u45:=f fun p=>r187 g p u43 u24 u36 u29 u39 a1 u37 u40 a0 u9 u31 a2 u17
 have u46:=t fun p=>o943 g u20 p u45 u5
 have u47:=t fun p=>o1238 g u37 u40 u45 p
 have u48:=t fun p=>o268 g u47 u39 p
 have u49:=f fun p=>o558 g u15 u47 p
 have u50:=f fun p=>o559 g u15 u48 p
 have u51:=t fun p=>o1356 g u33 p u49 u2
 have u52:=t fun p=>o1408 g a0 p u49 u2
 have u53:=f fun p=>o1427 g p u38 u49 u2
 have u54:=f fun p=>o431 g u41 p u52
 have u55:=t fun p=>o1212 g u37 u45 p u53
 have u56:=t fun p=>o1058 g u21 p u54 u19
 have u57:=t fun p=>o1348 g u33 u54 p u50
 have u58:=f fun p=>o556 g u15 u55 p
 have u59:=t fun p=>o962 g u56 u26 p u43
 have u60:=t fun p=>o1429 g u11 u58 p u2
 have u61:=f fun p=>o296 g u36 u59 p
 have u62:=f fun p=>o563 g u16 p u60
 have u63:=t fun p=>o1161 g u44 u57 u61 p
 have u64:=t fun p=>o1225 g u34 u51 p u62
 have u65:=f fun p=>o578 g u63 p u7
 have u66:=f fun p=>o339 g u46 u64 p
 o1403 g a0 u31 u66 u65
private lemma r189 (g:Ctx):F g 6 9 14→T g 4 9 14→F g 4 6 9→False:=
 fun a0 a1 a2=>
 have u0:=t fun p=>o178 g p a0 a1
 o179 g a2 a0 u0
private lemma r190 (g:Ctx):F g 5 7 12→T g 3 4 6→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=f fun p=>r170 g p
 have u7:=f fun p=>r185 g p a1
 have u8:=f fun p=>o543 g u5 u2 p
 have u9:=t fun p=>o1370 g u5 u2 p u4
 have u10:=t fun p=>o781 g p u8 u6 u1
 have u11:=t fun p=>o806 g u7 p u8 u6
 have u12:=f fun p=>o219 g u9 p a0
 have u13:=t fun p=>o1313 g u11 p u0 u4
 have u14:=f fun p=>o390 g p a1 u13
 have u15:=t fun p=>o709 g u3 u14 u7 p
 have u16:=t fun p=>o1037 g u10 u3 u14 p
 have u17:=t fun p=>o1358 g u15 p u6 u1
 have u18:=t fun p=>o1235 g u16 u17 p a0
 have u19:=t fun p=>o1238 g u16 u17 p u12
 r181 g u18 u19 a1
private lemma r191 (g:Ctx):T g 2 3 7→T g 3 4 6→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=f fun p=>r170 g p
 have u7:=f fun p=>r185 g p a1
 have u8:=t fun p=>r190 g p a1
 have u9:=f fun p=>o485 g a1 p u2
 have u10:=f fun p=>o543 g u5 u2 p
 have u11:=t fun p=>o806 g u7 p u10 u6
 have u12:=t fun p=>o1313 g u11 p u0 u4
 have u13:=f fun p=>o390 g p a1 u12
 have u14:=f fun p=>o481 g a1 u12 p
 have u15:=t fun p=>o709 g u3 u13 u7 p
 have u16:=t fun p=>r189 g p u15 u9
 have u17:=t fun p=>o1406 g u16 u14 p u1
 have u18:=t fun p=>r188 g u16 p a0 a1 u8
 have u19:=f fun p=>o504 g p u8 u17
 r186 g u18 u19 a0 a1
private lemma r192 (g:Ctx):F g 10 13 14→T g 3 4 6→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>r170 g p
 have u9:=f fun p=>r185 g p a1
 have u10:=f fun p=>r191 g p a1
 have u11:=f fun p=>o485 g a1 p u3
 have u12:=f fun p=>o247 g u0 u5 p
 have u13:=f fun p=>o543 g u6 u3 p
 have u14:=f fun p=>o41 g u4 u10 p
 have u15:=f fun p=>o72 g p u7 u10
 have u16:=t fun p=>o725 g u4 u10 p u1
 have u17:=f fun p=>o157 g p u6 u11
 have u18:=f fun p=>o246 g u12 u5 p
 have u19:=t fun p=>o781 g p u13 u8 u2
 have u20:=t fun p=>o806 g u9 p u13 u8
 have u21:=f fun p=>o1433 g p u13 u8 u2
 have u22:=t fun p=>o709 g u4 u15 u9 p
 have u23:=f fun p=>r181 g p u16 a1
 have u24:=t fun p=>o1048 g u19 u14 p u5
 have u25:=t fun p=>o1063 g u19 p u0 u5
 have u26:=t fun p=>o1313 g u20 p u0 u5
 have u27:=t fun p=>o1347 g u22 u17 p u21
 have u28:=t fun p=>o1349 g u22 u11 p u21
 have u29:=t fun p=>r189 g p u22 u11
 have u30:=t fun p=>o964 g u25 u4 p u23
 have u31:=f fun p=>o480 g a1 u26 p
 have u32:=f fun p=>o961 g p u26 u4 u10
 have u33:=t fun p=>o206 g u6 u27 p
 have u34:=f fun p=>o540 g u6 u28 p
 have u35:=t fun p=>o1403 g u29 u31 p a0
 have u36:=t fun p=>o1058 g u19 u32 p u18
 have u37:=t fun p=>r180 g p u32 a1
 have u38:=t fun p=>o67 g p u34 u19
 have u39:=t fun p=>o851 g u34 p u8 u2
 have u40:=f fun p=>o446 g u7 p u35
 have u41:=f fun p=>o483 g a1 u36 p
 have u42:=t fun p=>o1007 g u38 u4 u10 p
 have u43:=f fun p=>o549 g u33 p u39
 have u44:=t fun p=>o1407 g u29 u41 p a0
 have u45:=f fun p=>o515 g u42 p u39
 have u46:=t fun p=>o1059 g u19 u32 p u43
 have u47:=f fun p=>o473 g u24 p u44
 have u48:=t fun p=>o1061 g u19 p u40 u45
 have u49:=t fun p=>o1390 g u3 u0 u47 p
 have u50:=t fun p=>o869 g u37 u48 p u10
 have u51:=f fun p=>o571 g p u49 u39
 have u52:=f fun p=>o316 g u50 u30 p
 o1170 g a1 u46 u52 u51
private lemma r193 (g:Ctx):T g 3 4 6→False:=
 fun a0=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r22 g p
 have u9:=f fun p=>r170 g p
 have u10:=f fun p=>r185 g p a0
 have u11:=f fun p=>r191 g p a0
 have u12:=t fun p=>r192 g p a0
 have u13:=f fun p=>o543 g u6 u3 p
 have u14:=f fun p=>o1448 g u6 p
 have u15:=f fun p=>o72 g p u7 u11
 have u16:=t fun p=>o725 g u4 u11 p u1
 have u17:=t fun p=>o287 g p u2 u12
 have u18:=f fun p=>o578 g p u12 u8
 have u19:=f fun p=>o594 g p u12 u8
 have u20:=t fun p=>o781 g p u13 u9 u2
 have u21:=t fun p=>o806 g u10 p u13 u9
 have u22:=t fun p=>o841 g u0 u5 p u14
 have u23:=t fun p=>o709 g u4 u15 u10 p
 have u24:=f fun p=>r181 g p u16 a0
 have u25:=t fun p=>o288 g p u2 u17
 have u26:=t fun p=>o1037 g u20 u4 u15 p
 have u27:=t fun p=>o1063 g u20 p u0 u5
 have u28:=t fun p=>o1313 g u21 p u0 u5
 have u29:=f fun p=>o277 g p u22 u19
 have u30:=t fun p=>o1358 g u23 p u9 u2
 have u31:=f fun p=>o241 g p u25 u18
 have u32:=t fun p=>o964 g u27 u4 p u24
 have u33:=f fun p=>o961 g p u28 u4 u11
 have u34:=t fun p=>o1390 g u3 u0 p u29
 have u35:=t fun p=>o1237 g u26 u30 p u31
 have u36:=t fun p=>r180 g p u33 a0
 have u37:=f fun p=>o439 g u7 p u34
 have u38:=f fun p=>o317 g p u32 u35
 have u39:=t fun p=>o1060 g u20 p u37 u5
 o869 g u36 u39 u38 u11
private lemma r194 (g:Ctx):F g 2 3 7→T g 6 9 14→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1451 g p
 have u7:=t fun p=>r22 g p
 have u8:=f fun p=>r170 g p
 have u9:=f fun p=>r193 g p
 have u10:=f fun p=>o521 g p u5 u2
 have u11:=f fun p=>o543 g u5 u2 p
 have u12:=t fun p=>o1370 g u5 u2 p u4
 have u13:=f fun p=>o72 g p u6 a0
 have u14:=f fun p=>o1433 g p u11 u8 u1
 have u15:=f fun p=>o1434 g p u11 u8 u1
 have u16:=t fun p=>o697 g u3 u13 p u10
 have u17:=t fun p=>o698 g u3 u13 u9 p
 have u18:=t fun p=>o260 g p u14 a1
 have u19:=t fun p=>o262 g p u15 a1
 have u20:=f fun p=>o478 g u16 p u12
 have u21:=t fun p=>o1307 g u17 u2 p u4
 have u22:=f fun p=>o525 g u17 u18 p
 have u23:=t fun p=>o1301 g u17 u18 u20 p
 have u24:=f fun p=>o439 g u6 u21 p
 have u25:=t fun p=>o851 g u22 p u8 u1
 have u26:=f fun p=>o245 g u0 u24 p
 have u27:=t fun p=>o1398 g u19 u0 u24 p
 have u28:=f fun p=>o561 g u23 p u25
 have u29:=f fun p=>o594 g u27 p u7
 have u30:=t fun p=>o1308 g u17 u2 p u28
 have u31:=t fun p=>o1403 g a1 u26 p u29
 o446 g u6 u30 u31
private lemma r195 (g:Ctx):T g 0 1 2→F g 5 10 13→F g 9 14 15→F g 6 13 14→F g 5 10 11→F g 4 6 11→T g 1 2 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1451 g p
 have u5:=f fun p=>r170 g p
 have u6:=f fun p=>r193 g p
 have u7:=f fun p=>o296 g a0 a6 p
 have u8:=f fun p=>o543 g u3 u1 p
 have u9:=f fun p=>o292 g a0 p u4
 have u10:=t fun p=>o781 g p u8 u5 u0
 have u11:=t fun p=>o822 g p u8 u5 u0
 have u12:=t fun p=>o1041 g u10 u9 p a5
 have u13:=f fun p=>o1120 g p u11 u7 a4
 have u14:=f fun p=>o1158 g u12 p u7 a1
 have u15:=t fun p=>o727 g u2 u13 p a2
 o1280 g u15 u6 u14 a3
private lemma r196 (g:Ctx):T g 10 13 14→T g 6 9 14→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r22 g p
 have u9:=f fun p=>r170 g p
 have u10:=f fun p=>r193 g p
 have u11:=t fun p=>o287 g p u1 a0
 have u12:=f fun p=>o247 g u0 u4 p
 have u13:=f fun p=>o543 g u5 u2 p
 have u14:=f fun p=>o548 g u5 a1 p
 have u15:=t fun p=>o1370 g u5 u2 p u4
 have u16:=t fun p=>o1382 g u5 a1 p u1
 have u17:=t fun p=>o209 g u5 u6 p
 have u18:=f fun p=>o578 g p a0 u8
 have u19:=f fun p=>o594 g p a0 u8
 have u20:=t fun p=>o1412 g a1 p u9 u1
 have u21:=t fun p=>o288 g p u1 u11
 have u22:=f fun p=>o246 g u12 u4 p
 have u23:=t fun p=>o694 g p u13 u9 u1
 have u24:=t fun p=>o781 g p u13 u9 u1
 have u25:=t fun p=>o822 g p u13 u9 u1
 have u26:=t fun p=>o242 g p u9 u16
 have u27:=t fun p=>o213 g u17 u16 p
 have u28:=f fun p=>o240 g p u16 u18
 have u29:=f fun p=>o279 g p u21 u19
 have u30:=t fun p=>o1217 g u25 u10 p u22
 have u31:=f fun p=>o238 g p u26 u18
 have u32:=f fun p=>o555 g u27 p u8
 have u33:=t fun p=>o1393 g u6 u0 p u29
 have u34:=f fun p=>o439 g u7 p u33
 have u35:=f fun p=>o454 g p u15 u33
 have u36:=f fun p=>o497 g p u15 u33
 have u37:=t fun p=>o1219 g u25 p u34 u4
 have u38:=f fun p=>o1307 g p u2 u34 u4
 have u39:=t fun p=>o115 g p u36 u37
 have u40:=t fun p=>o698 g u3 p u10 u38
 have u41:=f fun p=>o389 g u40 u39 p
 have u42:=f fun p=>o1317 g u30 p u41 u28
 have u43:=f fun p=>o1328 g p u20 u41 u28
 have u44:=t fun p=>o1408 g a1 u42 p u1
 have u45:=t fun p=>o940 g u23 p u10 u43
 have u46:=t fun p=>o1050 g u24 p u10 u43
 have u47:=f fun p=>o558 g u15 p u44
 have u48:=t fun p=>o957 g u46 u37 p u35
 have u49:=f fun p=>r195 g p u18 u14 u32 u31 u43 u48
 have u50:=t fun p=>o875 g u45 u37 u49 p
 have u51:=t fun p=>o933 g u23 u49 u3 p
 have u52:=f fun p=>o355 g u50 p u33
 have u53:=f fun p=>o1121 g p u25 u52 u4
 have u54:=f fun p=>o1144 g u51 p u52 u47
 have u55:=t fun p=>o607 g u49 u3 u53 p
 o1288 g u55 u54 u9 u1
private lemma r197 (g:Ctx):T g 7 8 10→F g 0 1 2→T g 6 9 14→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1446 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>r170 g p
 have u9:=f fun p=>r193 g p
 have u10:=t fun p=>r194 g p a2
 have u11:=f fun p=>r196 g p a2
 have u12:=t fun p=>o1399 g a2 u0 u1 p
 have u13:=f fun p=>o1 g a1 u4 p
 have u14:=f fun p=>o247 g u0 u5 p
 have u15:=f fun p=>o264 g a0 p u5
 have u16:=f fun p=>o543 g u6 u3 p
 have u17:=f fun p=>o548 g u6 a2 p
 have u18:=t fun p=>o1370 g u6 u3 p u5
 have u19:=f fun p=>o439 g u7 p a0
 have u20:=t fun p=>o1412 g a2 p u8 u2
 have u21:=t fun p=>o597 g a1 u4 p u9
 have u22:=f fun p=>o413 g u10 p a0
 have u23:=f fun p=>o246 g u14 u5 p
 have u24:=t fun p=>o1371 g u6 u3 p u15
 have u25:=t fun p=>o694 g p u16 u8 u2
 have u26:=t fun p=>o781 g p u16 u8 u2
 have u27:=t fun p=>o822 g p u16 u8 u2
 have u28:=f fun p=>o556 g u18 a0 p
 have u29:=f fun p=>o557 g u18 a0 p
 have u30:=f fun p=>o1307 g p u3 u19 u5
 have u31:=f fun p=>o1204 g p u3 u22 u5
 have u32:=t fun p=>o933 g u25 a1 u4 p
 have u33:=t fun p=>o1060 g u26 p u19 u5
 have u34:=t fun p=>o1217 g u27 u9 p u23
 have u35:=t fun p=>o1219 g u27 p u19 u5
 have u36:=t fun p=>o1429 g u12 u28 p u2
 have u37:=t fun p=>o1407 g a2 p u29 u11
 have u38:=t fun p=>o603 g a1 u4 p u31
 have u39:=f fun p=>o394 g u21 u35 p
 have u40:=f fun p=>o563 g u24 p u36
 have u41:=f fun p=>o378 g p u34 u37
 have u42:=f fun p=>o430 g p u34 u37
 have u43:=f fun p=>o407 g u38 p u37
 have u44:=f fun p=>o1318 g u34 p u39 u40
 have u45:=f fun p=>o1330 g p u20 u39 u40
 have u46:=t fun p=>o614 g a1 p u42 u30
 have u47:=t fun p=>o813 g u43 u44 p u2
 have u48:=f fun p=>o1026 g p u27 u41 u45
 have u49:=t fun p=>o48 g u46 u33 p
 have u50:=f fun p=>o558 g u18 p u47
 have u51:=t fun p=>o627 g u13 u48 p u17
 have u52:=f fun p=>o355 g u49 p a0
 have u53:=t fun p=>o1288 g u51 p u8 u2
 o1144 g u32 u53 u52 u50
private lemma r198 (g:Ctx):F g 2 4 6→T g 3 11 12→T g 4 6 10→T g 7 12 13→T g 8 10 11→F g 11 14 15→F g 3 10 11→F g 4 6 11→F g 0 1 2→T g 7 10 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1451 g p
 have u6:=f fun p=>r170 g p
 have u7:=f fun p=>o103 g a0 a7 p
 have u8:=t fun p=>o787 g a0 a7 p a5
 have u9:=t fun p=>o615 g a8 p a0 a7
 have u10:=f fun p=>o453 g p u4 u1
 have u11:=f fun p=>o543 g u4 u1 p
 have u12:=t fun p=>o1370 g u4 u1 p u3
 have u13:=f fun p=>o102 g u7 a7 p
 have u14:=t fun p=>o261 g u1 u8 p
 have u15:=t fun p=>o49 g u9 u5 p
 have u16:=f fun p=>o351 g u9 u5 p
 have u17:=t fun p=>o694 g p u11 u6 u0
 have u18:=t fun p=>o822 g p u11 u6 u0
 have u19:=f fun p=>o108 g u10 u13 p
 have u20:=f fun p=>o359 g u15 p a9
 have u21:=t fun p=>o933 g u17 a8 u2 p
 have u22:=t fun p=>o935 g u17 a8 p u13
 have u23:=f fun p=>o1117 g p u18 a0 a7
 have u24:=t fun p=>o934 g u17 a8 p u19
 have u25:=t fun p=>o1145 g u21 a1 u20 p
 have u26:=t fun p=>o608 g a8 u2 u23 p
 have u27:=f fun p=>o353 g u24 p u12
 have u28:=t fun p=>o1297 g u26 a6 p a5
 have u29:=t fun p=>o1142 g u21 a1 u27 p
 have u30:=t fun p=>o1427 g a4 u28 p u0
 have u31:=f fun p=>o385 g p u29 a3
 have u32:=f fun p=>o558 g u12 p u30
 have u33:=f fun p=>o1326 g a2 p u16 u32
 have u34:=t fun p=>o1143 g u21 a1 p u33
 have u35:=t fun p=>o1411 g u14 u33 p u0
 have u36:=t fun p=>o980 g u22 u34 u31 p
 o563 g u36 u25 u35
private lemma r199 (g:Ctx):F g 4 7 8→T g 10 12 13→T g 4 6 10→T g 2 4 6→T g 3 11 12→T g 7 10 13→F g 0 1 2→T g 0 3 4→T g 3 9 10→F g 5 8 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=f fun p=>r170 g p
 have u6:=f fun p=>o543 g u4 u1 p
 have u7:=t fun p=>o1370 g u4 u1 p u3
 have u8:=t fun p=>o694 g p u6 u5 u0
 have u9:=t fun p=>o822 g p u6 u5 u0
 have u10:=f fun p=>o161 g p u7 a0
 have u11:=t fun p=>o933 g u8 a6 u2 p
 have u12:=t fun p=>o1219 g u9 p a0 u3
 have u13:=t fun p=>o1183 g a8 p u10 a9
 have u14:=t fun p=>o875 g a7 u12 a6 p
 have u15:=t fun p=>o857 g a7 u13 a6 p
 have u16:=f fun p=>o359 g u14 p a5
 have u17:=f fun p=>o353 g u15 p u7
 have u18:=t fun p=>o1145 g u11 a4 u16 p
 have u19:=t fun p=>o1103 g a3 a2 u17 p
 o563 g u19 u18 a1
private lemma r200 (g:Ctx):T g 3 9 14→F g 4 6 11→T g 6 9 14→F g 0 1 2→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=f fun p=>r196 g p a2
 have u10:=f fun p=>r197 g p a3 a2
 have u11:=t fun p=>o208 g u5 u2 p
 have u12:=t fun p=>o211 g u5 a2 p
 have u13:=f fun p=>o453 g p u5 u2
 have u14:=f fun p=>o543 g u5 u2 p
 have u15:=t fun p=>o1370 g u5 u2 p u4
 have u16:=t fun p=>o1288 g a0 p u7 u1
 have u17:=f fun p=>o1199 g p u2 u8 a1
 have u18:=t fun p=>o1279 g a0 u8 a1 p
 have u19:=f fun p=>o245 g u0 u10 p
 have u20:=t fun p=>o1390 g u2 u0 u10 p
 have u21:=t fun p=>o210 g u12 a2 p
 have u22:=t fun p=>o694 g p u14 u7 u1
 have u23:=t fun p=>o822 g p u14 u7 u1
 have u24:=f fun p=>o1433 g p u14 u7 u1
 have u25:=t fun p=>o603 g a3 u3 p u17
 have u26:=f fun p=>o553 g u11 u18 p
 have u27:=t fun p=>o1403 g a2 u19 p u9
 have u28:=t fun p=>o940 g u22 p u8 a1
 have u29:=t fun p=>o1221 g u23 p u0 u4
 have u30:=t fun p=>o153 g p u24 a0
 have u31:=t fun p=>o237 g p u24 u21
 have u32:=f fun p=>o446 g u6 p u27
 have u33:=f fun p=>o406 g u25 u29 p
 have u34:=f fun p=>o1210 g u30 p u8 a1
 have u35:=t fun p=>o206 g u5 u31 p
 have u36:=t fun p=>o1406 g a2 u33 p u1
 have u37:=t fun p=>o34 g p u34 u22
 have u38:=t fun p=>o851 g u34 p u7 u1
 have u39:=t fun p=>o919 g u37 a3 u3 p
 have u40:=f fun p=>o549 g u35 p u38
 have u41:=f fun p=>o571 g p u20 u38
 have u42:=f fun p=>o422 g u39 p u38
 have u43:=t fun p=>o1218 g u23 u8 p u40
 have u44:=t fun p=>r198 g p u16 u43 u36 u20 u26 u42 a1 a3 u27
 have u45:=t fun p=>o91 g p u13 u44
 have u46:=f fun p=>o435 g u44 u43 p
 have u47:=f fun p=>o436 g u44 u43 p
 have u48:=f fun p=>o424 g u45 p u15
 have u49:=t fun p=>o1411 g a2 u46 p u1
 have u50:=t fun p=>o1283 g a0 p u47 u9
 have u51:=t fun p=>r199 g p u49 u43 u44 u16 u27 a3 u28 u30 u41
 have u52:=f fun p=>o333 g u28 p u51
 have u53:=t fun p=>o1220 g u23 u52 u32 p
 have u54:=f fun p=>o561 g p u53 u38
 have u55:=t fun p=>o1095 g u25 u50 p u54
 have u56:=t fun p=>o1179 g u50 p u48 u54
 have u57:=f fun p=>o353 g p u55 u15
 o857 g u28 u56 a3 u57
private lemma r201 (g:Ctx):F g 5 7 10→T g 0 3 4→F g 0 1 2→T g 3 9 10→F g 4 5 7→T g 4 6 10→T g 2 4 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1447 g p
 have u2:=t fun p=>o1449 g p
 have u3:=t fun p=>o1182 g a3 p a4 a0
 have u4:=t fun p=>o1103 g a6 a5 p a0
 have u5:=t fun p=>o1370 g u2 u0 p u1
 have u6:=t fun p=>o857 g a1 u3 a2 p
 o353 g u6 u4 u5
private lemma r202 (g:Ctx):F g 4 6 11→F g 0 1 2→T g 6 9 14→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=f fun p=>r196 g p a2
 have u10:=f fun p=>r197 g p a1 a2
 have u11:=f fun p=>r200 g p a0 a2 a1
 have u12:=t fun p=>o208 g u5 u2 p
 have u13:=t fun p=>o211 g u5 a2 p
 have u14:=f fun p=>o543 g u5 u2 p
 have u15:=t fun p=>o1370 g u5 u2 p u4
 have u16:=f fun p=>o245 g u0 u10 p
 have u17:=t fun p=>o607 g a1 u3 p u11
 have u18:=f fun p=>o159 g p u12 a0
 have u19:=t fun p=>o210 g u13 a2 p
 have u20:=t fun p=>o694 g p u14 u7 u1
 have u21:=t fun p=>o822 g p u14 u7 u1
 have u22:=f fun p=>o1433 g p u14 u7 u1
 have u23:=t fun p=>o1403 g a2 u16 p u9
 have u24:=t fun p=>o940 g u20 p u8 a0
 have u25:=t fun p=>o1116 g u17 u21 p u18
 have u26:=t fun p=>o1117 g u17 u21 p a0
 have u27:=t fun p=>o237 g p u22 u19
 have u28:=t fun p=>o260 g p u22 a2
 have u29:=f fun p=>o446 g u6 p u23
 have u30:=f fun p=>o424 g u25 p u15
 have u31:=t fun p=>o206 g u5 u27 p
 have u32:=f fun p=>o540 g u5 u28 p
 have u33:=t fun p=>o152 g p u32 u21
 have u34:=t fun p=>o851 g u32 p u7 u1
 have u35:=f fun p=>o549 g u31 p u34
 have u36:=t fun p=>o1218 g u21 u8 p u35
 have u37:=t fun p=>r201 g p u24 a1 u33 u30 u36 u26
 have u38:=f fun p=>o561 g u37 p u34
 have u39:=t fun p=>o1122 g u17 u21 p u38
 have u40:=t fun p=>o1220 g u21 p u29 u38
 have u41:=f fun p=>o359 g p u39 u23
 o875 g u24 u40 a1 u41
private lemma r203 (g:Ctx):T g 5 7 10→T g 2 3 4→T g 8 10 11→T g 6 9 14→F g 6 7 10→T g 7 10 12→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1451 g p
 have u5:=f fun p=>r170 g p
 have u6:=f fun p=>r193 g p
 have u7:=t fun p=>o203 g p a4 a0
 have u8:=f fun p=>o563 g a0 a5 p
 have u9:=f fun p=>o543 g u3 u1 p
 have u10:=t fun p=>o1370 g u3 u1 p u2
 have u11:=f fun p=>o445 g u4 p a5
 have u12:=t fun p=>o1411 g a3 p u8 u0
 have u13:=t fun p=>o822 g p u9 u5 u0
 have u14:=f fun p=>o1433 g p u9 u5 u0
 have u15:=t fun p=>o260 g p u14 a3
 have u16:=f fun p=>o540 g u3 u15 p
 have u17:=t fun p=>o851 g u16 p u5 u0
 have u18:=f fun p=>o549 g u7 p u17
 have u19:=f fun p=>o561 g a0 p u17
 have u20:=t fun p=>o1218 g u13 u6 p u18
 have u21:=t fun p=>o1220 g u13 p u11 u19
 have u22:=t fun p=>o1402 g a3 a4 u19 p
 have u23:=f fun p=>o393 g a1 u21 p
 have u24:=t fun p=>o1427 g a2 u22 p u0
 have u25:=t fun p=>o1326 g u20 u12 u23 p
 o558 g u10 u25 u24
private lemma r204 (g:Ctx):T g 3 4 7→F g 5 7 10→F g 6 10 11→T g 1 3 6→T g 8 11 14→T g 8 10 11→T g 7 12 13→T g 6 11 12→T g 4 6 11→F g 3 5 7→T g 2 3 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=f fun p=>o116 g a0 p a9
 have u5:=f fun p=>o393 g a10 a0 p
 have u6:=t fun p=>o1370 g u3 u1 p u2
 have u7:=t fun p=>o1327 g a8 a7 u4 p
 have u8:=t fun p=>o1329 g a8 a7 u5 p
 have u9:=f fun p=>o385 g p u7 a6
 have u10:=f fun p=>o569 g u7 a6 p
 have u11:=f fun p=>o558 g u6 u8 p
 have u12:=f fun p=>o985 g a3 p u9 a1
 have u13:=f fun p=>o1427 g a5 p u11 u0
 have u14:=f fun p=>o1431 g a4 p u11 u10
 o817 g u12 a2 u13 u14
private lemma r205 (g:Ctx):F g 0 1 2→T g 6 9 14→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=f fun p=>r196 g p a1
 have u10:=f fun p=>r197 g p a0 a1
 have u11:=t fun p=>r202 g p a0 a1
 have u12:=f fun p=>o1 g a0 u3 p
 have u13:=t fun p=>o1400 g a1 u0 u4 p
 have u14:=t fun p=>o211 g u5 a1 p
 have u15:=f fun p=>o496 g p u5 u2
 have u16:=f fun p=>o521 g p u5 u2
 have u17:=f fun p=>o543 g u5 u2 p
 have u18:=t fun p=>o1370 g u5 u2 p u4
 have u19:=t fun p=>o1412 g a1 p u7 u1
 have u20:=t fun p=>o597 g a0 u3 p u8
 have u21:=f fun p=>o245 g u0 u10 p
 have u22:=t fun p=>o1390 g u2 u0 u10 p
 have u23:=t fun p=>o210 g u14 a1 p
 have u24:=t fun p=>o602 g a0 u3 p u15
 have u25:=t fun p=>o694 g p u17 u7 u1
 have u26:=t fun p=>o822 g p u17 u7 u1
 have u27:=f fun p=>o1433 g p u17 u7 u1
 have u28:=f fun p=>o437 g p u11 u19
 have u29:=t fun p=>o1403 g a1 u21 p u9
 have u30:=f fun p=>o400 g u24 p u18
 have u31:=t fun p=>o1221 g u26 p u0 u4
 have u32:=t fun p=>o237 g p u27 u23
 have u33:=t fun p=>o260 g p u27 a1
 have u34:=f fun p=>o446 g u6 p u29
 have u35:=t fun p=>o206 g u5 u32 p
 have u36:=f fun p=>o540 g u5 u33 p
 have u37:=t fun p=>o1330 g u11 u19 u34 p
 have u38:=t fun p=>o152 g p u36 u26
 have u39:=t fun p=>o851 g u36 p u7 u1
 have u40:=f fun p=>r203 g p u20 u22 a1 u21 u37
 have u41:=f fun p=>o549 g u35 p u39
 have u42:=f fun p=>o1176 g p u33 u30 u40
 have u43:=t fun p=>o603 g a0 u3 p u42
 have u44:=f fun p=>o406 g u43 u31 p
 have u45:=f fun p=>o412 g u43 p u19
 have u46:=t fun p=>o1406 g a1 u44 p u1
 have u47:=t fun p=>o936 g u25 u12 p u45
 have u48:=f fun p=>r204 g p u40 u41 u47 u13 u22 u46 u19 u11 u30 u20
 have u49:=t fun p=>o1185 g u38 u48 p u10
 have u50:=f fun p=>o351 g p u6 u49
 have u51:=t fun p=>o612 g a0 u50 p u16
 have u52:=t fun p=>o614 g a0 u50 u28 p
 have u53:=f fun p=>o424 g u51 p u18
 o1301 g u52 u33 u53 u40
private lemma r206 (g:Ctx):F g 2 4 5→F g 3 6 11→T g 1 3 5→F g 0 2 4→F g 1 2 4→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=t fun p=>o1449 g p
 have u3:=f fun p=>r170 g p
 have u4:=f fun p=>o855 g p a2 a3 a0
 have u5:=f fun p=>o521 g p u2 u1
 have u6:=f fun p=>o543 g u2 u1 p
 have u7:=f fun p=>o954 g p a4 a0 u5
 have u8:=t fun p=>o694 g p u6 u3 u0
 o936 g u8 u4 u7 a1
private lemma r207 (g:Ctx):F g 3 4 7→F g 5 7 10→T g 6 9 14→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1451 g p
 have u6:=t fun p=>r22 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=f fun p=>r196 g p a2
 have u10:=t fun p=>r205 g p a2
 have u11:=f fun p=>o247 g u0 u3 p
 have u12:=t fun p=>o211 g u4 a2 p
 have u13:=f fun p=>o543 g u4 u2 p
 have u14:=f fun p=>o548 g u4 a2 p
 have u15:=t fun p=>o1370 g u4 u2 p u3
 have u16:=t fun p=>o1371 g u4 u2 a1 p
 have u17:=t fun p=>o1412 g a2 p u7 u1
 have u18:=f fun p=>o292 g u10 p u5
 have u19:=t fun p=>o846 g u11 p u7 u1
 have u20:=t fun p=>o210 g u12 a2 p
 have u21:=t fun p=>o1386 g u12 p u7 u1
 have u22:=t fun p=>o694 g p u13 u7 u1
 have u23:=t fun p=>o781 g p u13 u7 u1
 have u24:=t fun p=>o822 g p u13 u7 u1
 have u25:=f fun p=>o1433 g p u13 u7 u1
 have u26:=f fun p=>o447 g u5 p u19
 have u27:=t fun p=>o1219 g u24 a0 p u3
 have u28:=t fun p=>o237 g p u25 u20
 have u29:=t fun p=>o260 g p u25 a2
 have u30:=t fun p=>o941 g u22 p a0 u26
 have u31:=t fun p=>o1051 g u23 p a0 u26
 have u32:=t fun p=>o105 g u5 u27 p
 have u33:=f fun p=>o322 g p u5 u27
 have u34:=f fun p=>o440 g u5 u27 p
 have u35:=f fun p=>o441 g u5 u27 p
 have u36:=t fun p=>o206 g u4 u28 p
 have u37:=f fun p=>o540 g u4 u29 p
 have u38:=t fun p=>o104 g u32 u27 p
 have u39:=f fun p=>o18 g p u30 u33
 have u40:=f fun p=>o248 g u0 u34 p
 have u41:=t fun p=>o1401 g a2 u0 u35 p
 have u42:=t fun p=>o67 g p u37 u23
 have u43:=t fun p=>o152 g p u37 u24
 have u44:=t fun p=>o851 g u37 p u7 u1
 have u45:=f fun p=>o298 g u10 p u38
 have u46:=t fun p=>o1406 g a2 u40 p u1
 have u47:=f fun p=>o576 g p u41 u6
 have u48:=f fun p=>o474 g p u16 u44
 have u49:=f fun p=>o549 g u36 p u44
 have u50:=f fun p=>o449 g u5 p u46
 have u51:=f fun p=>o987 g p u43 u45 u48
 have u52:=t fun p=>o1218 g u24 u8 p u49
 have u53:=f fun p=>o1240 g p u21 a0 u50
 have u54:=f fun p=>o1247 g p u17 a0 u50
 have u55:=t fun p=>o939 g u22 u39 p u53
 have u56:=f fun p=>o400 g u55 p u15
 have u57:=t fun p=>o1016 g u42 p u56 a1
 have u58:=t fun p=>r206 g p u54 u57 u33 u18
 have u59:=f fun p=>o424 g u58 p u15
 have u60:=t fun p=>o1182 g u43 p u59 a1
 have u61:=f fun p=>o300 g p u31 u60
 have u62:=f fun p=>o331 g u30 u60 p
 have u63:=t fun p=>o627 g u61 u51 p u14
 have u64:=t fun p=>o936 g u22 u61 p u54
 have u65:=f fun p=>o1336 g u52 p u62 u47
 have u66:=f fun p=>o984 g u64 p u45 u48
 o1283 g u63 u66 u65 u9
private lemma r208 (g:Ctx):F g 2 3 4→F g 5 7 10→T g 6 9 10→False:=
 fun a0 a1 a2=>
 have u0:=t fun p=>o1445 g p
 have u1:=f fun p=>o1446 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=f fun p=>r193 g p
 have u5:=f fun p=>o520 g p u3 a2
 have u6:=t fun p=>o1370 g u3 u0 p u2
 have u7:=t fun p=>o698 g u1 a0 u4 p
 have u8:=t fun p=>o697 g u1 a0 p u5
 have u9:=t fun p=>o1301 g u7 a2 p a1
 o478 g u8 u9 u6
private lemma r209 (g:Ctx):F g 0 1 3→T g 7 12 13→T g 8 11 14→T g 8 10 11→T g 6 11 12→F g 4 7 8→F g 1 2 4→F g 6 10 11→T g 2 3 4→F g 3 5 7→F g 3 6 9→F g 1 3 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=f fun p=>r170 g p
 have u5:=t fun p=>o623 g a0 a11 a10 p
 have u6:=f fun p=>o887 g p a0 a11 a10
 have u7:=f fun p=>o543 g u3 u1 p
 have u8:=t fun p=>o1370 g u3 u1 p u2
 have u9:=t fun p=>o644 g u6 p u7 u4
 have u10:=t fun p=>o694 g p u7 u4 u0
 have u11:=t fun p=>o936 g u10 a0 a11 p
 have u12:=f fun p=>o412 g p u11 a4
 have u13:=t fun p=>o1248 g u11 a4 a9 p
 have u14:=f fun p=>o69 g a8 p u12
 have u15:=f fun p=>o569 g u13 a1 p
 have u16:=t fun p=>o1041 g u9 a6 u14 p
 have u17:=t fun p=>o1329 g u16 a4 a5 p
 have u18:=f fun p=>o558 g u8 u17 p
 have u19:=f fun p=>o1427 g a3 p u18 u0
 have u20:=f fun p=>o1431 g a2 p u18 u15
 o1416 g u5 a7 u19 u20
private lemma r210 (g:Ctx):F g 1 3 4→F g 4 7 8→T g 6 11 12→T g 2 3 4→F g 3 4 9→F g 9 14 15→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=f fun p=>r170 g p
 have u5:=f fun p=>r193 g p
 have u6:=t fun p=>o748 g a0 a4 p a5
 have u7:=f fun p=>o187 g a1 u2 p
 have u8:=f fun p=>o543 g u3 u1 p
 have u9:=t fun p=>o1370 g u3 u1 p u2
 have u10:=f fun p=>o186 g u7 u2 p
 have u11:=t fun p=>o781 g p u8 u4 u0
 have u12:=t fun p=>o1050 g u11 a0 u5 p
 have u13:=t fun p=>o1052 g u11 a0 p u10
 have u14:=t fun p=>o1329 g u12 a2 a1 p
 have u15:=f fun p=>o397 g a3 u13 p
 have u16:=f fun p=>o558 g u9 u14 p
 o1356 g u6 u15 u16 u0
private lemma r211 (g:Ctx):T g 7 8 12→F g 5 7 10→T g 6 9 14→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=t fun p=>r194 g p a2
 have u10:=t fun p=>r205 g p a2
 have u11:=t fun p=>r207 g p a1 a2
 have u12:=f fun p=>o247 g u0 u4 p
 have u13:=t fun p=>o1400 g a2 u0 u4 p
 have u14:=t fun p=>o211 g u5 a2 p
 have u15:=f fun p=>o543 g u5 u2 p
 have u16:=f fun p=>o548 g u5 a2 p
 have u17:=t fun p=>o1370 g u5 u2 p u4
 have u18:=t fun p=>o1371 g u5 u2 a1 p
 have u19:=f fun p=>o440 g u6 p a0
 have u20:=t fun p=>o1412 g a2 p u7 u1
 have u21:=f fun p=>o414 g u9 p a0
 have u22:=f fun p=>o292 g u10 p u6
 have u23:=f fun p=>o246 g u12 u4 p
 have u24:=t fun p=>o210 g u14 a2 p
 have u25:=t fun p=>o781 g p u15 u7 u1
 have u26:=t fun p=>o822 g p u15 u7 u1
 have u27:=t fun p=>o838 g p u15 u7 u1
 have u28:=f fun p=>o1433 g p u15 u7 u1
 have u29:=f fun p=>o498 g p u17 a0
 have u30:=f fun p=>o558 g u17 a0 p
 have u31:=t fun p=>o265 g u4 p u18
 have u32:=f fun p=>o1307 g p u2 u19 u4
 have u33:=f fun p=>o1204 g p u2 u21 u4
 have u34:=t fun p=>o1217 g u26 u8 p u23
 have u35:=f fun p=>o1193 g p u27 u21 u4
 have u36:=t fun p=>o237 g p u28 u24
 have u37:=t fun p=>o260 g p u28 a2
 have u38:=t fun p=>o115 g p u29 u11
 have u39:=t fun p=>o1408 g a2 p u30 u1
 have u40:=t fun p=>o698 g u3 p u8 u32
 have u41:=t fun p=>o206 g u5 u36 p
 have u42:=f fun p=>o540 g u5 u37 p
 have u43:=t fun p=>o171 g u34 u39 p
 have u44:=f fun p=>o431 g p u34 u39
 have u45:=f fun p=>o395 g u40 u11 p
 have u46:=t fun p=>r210 g p u19 u20 u40 u35 u16
 have u47:=t fun p=>o851 g u42 p u7 u1
 have u48:=t fun p=>o1041 g u25 u22 u44 p
 have u49:=f fun p=>o169 g u43 p u45
 have u50:=f fun p=>o300 g p u46 u38
 have u51:=f fun p=>o549 g u41 p u47
 have u52:=t fun p=>o1406 g a2 u49 p u1
 have u53:=f fun p=>r204 g u11 a1 u51 p u13 u31 u52 u20 u48 u29 u40
 r209 g u50 u52 u13 u31 u20 u19 u22 u51 u40 u29 u33 u53
private lemma r212 (g:Ctx):F g 5 7 10→T g 6 9 14→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1444 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1447 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1451 g p
 have u5:=f fun p=>r170 g p
 have u6:=f fun p=>r193 g p
 have u7:=f fun p=>r196 g p a1
 have u8:=t fun p=>r205 g p a1
 have u9:=t fun p=>r207 g p a0 a1
 have u10:=f fun p=>r211 g p a0 a1
 have u11:=t fun p=>o211 g u3 a1 p
 have u12:=f fun p=>o543 g u3 u1 p
 have u13:=f fun p=>o548 g u3 a1 p
 have u14:=t fun p=>o1370 g u3 u1 p u2
 have u15:=t fun p=>o1371 g u3 u1 a0 p
 have u16:=t fun p=>o1412 g a1 p u5 u0
 have u17:=f fun p=>o292 g u8 p u4
 have u18:=t fun p=>o210 g u11 a1 p
 have u19:=t fun p=>o694 g p u12 u5 u0
 have u20:=t fun p=>o781 g p u12 u5 u0
 have u21:=t fun p=>o822 g p u12 u5 u0
 have u22:=t fun p=>o838 g p u12 u5 u0
 have u23:=f fun p=>o1433 g p u12 u5 u0
 have u24:=f fun p=>o216 g u14 p a0
 have u25:=t fun p=>o237 g p u23 u18
 have u26:=t fun p=>o260 g p u23 a1
 have u27:=t fun p=>o206 g u3 u25 p
 have u28:=f fun p=>o540 g u3 u26 p
 have u29:=t fun p=>r208 g p a0 u26
 have u30:=t fun p=>o152 g p u28 u21
 have u31:=t fun p=>o851 g u28 p u5 u0
 have u32:=f fun p=>o393 g u29 u9 p
 have u33:=f fun p=>o399 g u29 p u22
 have u34:=f fun p=>o474 g p u15 u31
 have u35:=f fun p=>o549 g u27 p u31
 have u36:=f fun p=>o1329 g p u16 u32 u10
 have u37:=t fun p=>r210 g p u32 u16 u29 u33 u13
 have u38:=t fun p=>o1218 g u21 u6 p u35
 have u39:=f fun p=>o129 g u6 u36 p
 have u40:=t fun p=>o1041 g u20 u17 p u36
 have u41:=f fun p=>o301 g p u37 u9
 have u42:=f fun p=>o128 g u39 u36 p
 have u43:=f fun p=>o436 g u40 u38 p
 have u44:=t fun p=>o1105 g u40 u38 p u24
 have u45:=t fun p=>o936 g u19 u41 p u42
 have u46:=f fun p=>o298 g u8 p u44
 have u47:=f fun p=>o984 g u45 p u46 u34
 have u48:=f fun p=>o987 g p u30 u46 u34
 have u49:=f fun p=>o1283 g p u47 u43 u7
 o627 g u41 u48 u49 u13
private lemma r213 (g:Ctx):T g 2 4 6→F g 2 5 8→T g 6 9 14→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1442 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=f fun p=>r170 g p
 have u7:=f fun p=>r193 g p
 have u8:=f fun p=>r196 g p a2
 have u9:=t fun p=>r212 g p a2
 have u10:=f fun p=>o247 g u0 u4 p
 have u11:=f fun p=>o543 g u5 u3 p
 have u12:=t fun p=>o1370 g u5 u3 p u4
 have u13:=t fun p=>o202 g u1 u9 p
 have u14:=f fun p=>o246 g u10 u4 p
 have u15:=t fun p=>o822 g p u11 u6 u2
 have u16:=f fun p=>o1433 g p u11 u6 u2
 have u17:=t fun p=>o1217 g u15 u7 p u14
 have u18:=t fun p=>o260 g p u16 a2
 have u19:=f fun p=>o430 g a0 u17 p
 have u20:=f fun p=>o540 g u5 u18 p
 have u21:=t fun p=>o1407 g a2 u19 p u8
 have u22:=t fun p=>o851 g u20 p u6 u2
 have u23:=f fun p=>o557 g u12 p u21
 have u24:=f fun p=>o549 g u13 p u22
 have u25:=t fun p=>o1390 g u3 u0 u23 p
 have u26:=t fun p=>o1218 g u15 u7 p u24
 have u27:=f fun p=>o571 g p u25 u22
 o1104 g a0 u26 a1 u27
private lemma r214 (g:Ctx):F g 4 7 8→T g 2 3 4→T g 6 9 14→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1441 g p
 have u2:=t fun p=>o1442 g p
 have u3:=f fun p=>o1444 g p
 have u4:=t fun p=>o1445 g p
 have u5:=f fun p=>o1447 g p
 have u6:=t fun p=>o1449 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>r170 g p
 have u9:=f fun p=>r193 g p
 have u10:=f fun p=>r196 g p a2
 have u11:=t fun p=>r205 g p a2
 have u12:=t fun p=>r212 g p a2
 have u13:=t fun p=>o1399 g a2 u0 u1 p
 have u14:=f fun p=>o1307 g p u4 a0 u5
 have u15:=f fun p=>o543 g u6 u4 p
 have u16:=f fun p=>o548 g u6 a2 p
 have u17:=t fun p=>o1370 g u6 u4 p u5
 have u18:=t fun p=>o1412 g a2 p u8 u3
 have u19:=f fun p=>o292 g u11 p u7
 have u20:=t fun p=>o202 g u2 u12 p
 have u21:=f fun p=>o123 g u9 u14 p
 have u22:=t fun p=>o694 g p u15 u8 u3
 have u23:=t fun p=>o781 g p u15 u8 u3
 have u24:=t fun p=>o822 g p u15 u8 u3
 have u25:=f fun p=>o1433 g p u15 u8 u3
 have u26:=t fun p=>r210 g p a0 u18 a1 u21 u16
 have u27:=t fun p=>o1060 g u23 p a0 u5
 have u28:=t fun p=>o1219 g u24 p a0 u5
 have u29:=t fun p=>o260 g p u25 a2
 have u30:=t fun p=>o55 g u26 u27 p
 have u31:=f fun p=>o364 g u26 u28 p
 have u32:=f fun p=>o540 g u6 u29 p
 have u33:=t fun p=>o851 g u32 p u8 u3
 have u34:=f fun p=>o549 g u20 p u33
 have u35:=f fun p=>o561 g u12 p u33
 have u36:=t fun p=>o1218 g u24 u9 p u34
 have u37:=f fun p=>o167 g u36 p u31
 have u38:=t fun p=>o1403 g a2 u37 p u10
 have u39:=f fun p=>o374 g u30 p u38
 have u40:=f fun p=>o461 g p u12 u38
 have u41:=t fun p=>o944 g u22 p u39 u35
 have u42:=t fun p=>o957 g u26 u28 p u40
 have u43:=f fun p=>o295 g u11 u42 p
 have u44:=f fun p=>r213 g p u43 a2
 have u45:=t fun p=>o1041 g u23 u19 u44 p
 have u46:=t fun p=>o1329 g u45 u18 a0 p
 have u47:=t fun p=>o1330 g u45 u18 u31 p
 have u48:=f fun p=>o338 g u41 p u46
 have u49:=f fun p=>o563 g u12 u47 p
 have u50:=f fun p=>r203 g u12 a1 p a2 u37 u47
 have u51:=t fun p=>o1429 g u13 p u49 u3
 have u52:=t fun p=>o1222 g u24 u48 p u50
 o556 g u17 u52 u51
private lemma r215 (g:Ctx):T g 2 3 4→T g 6 9 14→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1451 g p
 have u6:=f fun p=>r170 g p
 have u7:=f fun p=>r196 g p a1
 have u8:=t fun p=>r212 g p a1
 have u9:=t fun p=>r214 g p a0 a1
 have u10:=f fun p=>o247 g u0 u3 p
 have u11:=f fun p=>o543 g u4 u2 p
 have u12:=f fun p=>o393 g a0 p u9
 have u13:=f fun p=>o439 g u5 u9 p
 have u14:=t fun p=>o846 g u10 p u6 u1
 have u15:=t fun p=>o822 g p u11 u6 u1
 have u16:=f fun p=>o245 g u0 u13 p
 have u17:=t fun p=>o1390 g u2 u0 u13 p
 have u18:=t fun p=>o1403 g a1 u16 p u7
 have u19:=f fun p=>r203 g u8 a0 u17 a1 u16 p
 have u20:=f fun p=>o446 g u5 p u18
 have u21:=f fun p=>o269 g p u14 u19
 o1220 g u15 u12 u20 u21
private lemma r216 (g:Ctx):T g 6 9 14→False:=
 fun a0=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=f fun p=>r196 g p a0
 have u10:=t fun p=>r212 g p a0
 have u11:=f fun p=>r215 g p a0
 have u12:=f fun p=>o543 g u5 u2 p
 have u13:=t fun p=>o698 g u3 u11 u8 p
 have u14:=f fun p=>o1433 g p u12 u7 u1
 have u15:=t fun p=>o1307 g u13 u2 p u4
 have u16:=t fun p=>o260 g p u14 a0
 have u17:=f fun p=>o439 g u6 u15 p
 have u18:=f fun p=>o525 g u13 u16 p
 have u19:=f fun p=>o245 g u0 u17 p
 have u20:=t fun p=>o851 g u18 p u7 u1
 have u21:=t fun p=>o1403 g a0 u19 p u9
 have u22:=f fun p=>o561 g u10 p u20
 have u23:=f fun p=>o446 g u6 p u21
 o1308 g u13 u2 u23 u22
private lemma r217 (g:Ctx):T g 4 7 10→F g 2 3 4→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=t fun p=>r22 g p
 have u9:=f fun p=>r170 g p
 have u10:=f fun p=>r193 g p
 have u11:=f fun p=>r216 g p
 have u12:=f fun p=>o247 g u0 u4 p
 have u13:=f fun p=>o521 g p u5 u2
 have u14:=f fun p=>o543 g u5 u2 p
 have u15:=t fun p=>o1370 g u5 u2 p u4
 have u16:=f fun p=>o1448 g u5 p
 have u17:=f fun p=>o444 g u7 a0 p
 have u18:=f fun p=>o445 g u7 a0 p
 have u19:=t fun p=>o597 g p u3 a1 u10
 have u20:=t fun p=>o698 g u3 a1 u10 p
 have u21:=t fun p=>o702 g u3 a1 u10 p
 have u22:=t fun p=>o251 g u12 p u2
 have u23:=t fun p=>o846 g u12 p u9 u1
 have u24:=t fun p=>o697 g u3 a1 p u13
 have u25:=t fun p=>o781 g p u14 u9 u1
 have u26:=t fun p=>o838 g p u14 u9 u1
 have u27:=t fun p=>o841 g u0 u4 p u16
 have u28:=f fun p=>o253 g u12 u17 p
 have u29:=t fun p=>o850 g u17 p u9 u1
 have u30:=t fun p=>o1307 g u20 u2 p u4
 have u31:=f fun p=>o442 g u7 p u22
 have u32:=f fun p=>o447 g u7 p u23
 have u33:=f fun p=>o478 g u24 p u15
 have u34:=t fun p=>o1063 g u25 p u0 u4
 have u35:=t fun p=>o255 g p u28 u2
 have u36:=f fun p=>o439 g u7 u30 p
 have u37:=t fun p=>o703 g u3 a1 p u31
 have u38:=f fun p=>o164 g u33 u32 p
 have u39:=t fun p=>o1304 g u20 u2 u33 p
 have u40:=f fun p=>o245 g u0 u36 p
 have u41:=t fun p=>o1390 g u2 u0 u36 p
 have u42:=t fun p=>o1393 g u6 u0 u36 p
 have u43:=t fun p=>o826 g u38 p u9 u1
 have u44:=f fun p=>o462 g p u39 u23
 have u45:=f fun p=>o502 g p u39 u23
 have u46:=t fun p=>o845 g u40 u18 p u1
 have u47:=t fun p=>o277 g u41 u27 p
 have u48:=f fun p=>o571 g p u41 u29
 have u49:=t fun p=>o964 g u34 u3 p u45
 have u50:=f fun p=>o592 g u42 u46 p
 have u51:=f fun p=>o594 g u47 p u8
 have u52:=t fun p=>o1106 g u7 a0 p u48
 have u53:=t fun p=>o1171 g u37 a0 p u48
 have u54:=f fun p=>o403 g u49 p u43
 have u55:=f fun p=>o1438 g p u14 u9 u50
 have u56:=f fun p=>o295 g u19 p u52
 have u57:=f fun p=>o316 g p u49 u53
 have u58:=t fun p=>o1361 g u21 u31 p u55
 have u59:=f fun p=>o860 g p u57 a1 u10
 have u60:=t fun p=>o640 g u59 p u11 u55
 have u61:=t fun p=>o977 g u60 u3 a1 p
 have u62:=t fun p=>o979 g u60 u56 u44 p
 have u63:=t fun p=>o991 g u60 u35 u56 p
 have u64:=t fun p=>o1034 g u60 u2 p u54
 have u65:=t fun p=>o1383 g u62 u58 p u51
 have u66:=f fun p=>o467 g u63 p u29
 have u67:=f fun p=>o367 g u64 p u65
 o1192 g u61 u26 u67 u66
private lemma r218 (g:Ctx):T g 10 11 12→F g 2 3 4→False:=
 fun a0 a1=>
 have u0:=t fun p=>o1443 g p
 have u1:=t fun p=>o1445 g p
 have u2:=f fun p=>o1446 g p
 have u3:=f fun p=>r193 g p
 have u4:=f fun p=>r217 g p a1
 have u5:=f fun p=>o585 g u0 p a0
 have u6:=t fun p=>o698 g u2 a1 u3 p
 have u7:=t fun p=>o256 g p u5 u1
 have u8:=t fun p=>o1308 g u6 u1 u4 p
 have u9:=t fun p=>r208 g a1 p u7
 o561 g u9 u8 a0
private lemma r219 (g:Ctx):F g 3 4 9→F g 2 3 4→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=f fun p=>r217 g p a1
 have u10:=f fun p=>r218 g p a1
 have u11:=t fun p=>o706 g u3 a1 a0 p
 have u12:=t fun p=>o709 g u3 a1 a0 p
 have u13:=f fun p=>o977 g p u3 a1 a0
 have u14:=f fun p=>o247 g u0 u4 p
 have u15:=f fun p=>o521 g p u5 u2
 have u16:=f fun p=>o543 g u5 u2 p
 have u17:=t fun p=>o1370 g u5 u2 p u4
 have u18:=t fun p=>o698 g u3 a1 u8 p
 have u19:=t fun p=>o785 g p u10 u7 u1
 have u20:=t fun p=>o851 g p u10 u7 u1
 have u21:=t fun p=>o190 g u9 p u11
 have u22:=t fun p=>o1358 g u12 p u7 u1
 have u23:=t fun p=>o846 g u14 p u7 u1
 have u24:=t fun p=>o697 g u3 a1 p u15
 have u25:=f fun p=>o1433 g p u16 u7 u1
 have u26:=t fun p=>o1307 g u18 u2 p u4
 have u27:=t fun p=>o1064 g u19 u3 a1 p
 have u28:=f fun p=>o525 g u18 p u20
 have u29:=f fun p=>o560 g p u21 u20
 have u30:=f fun p=>o478 g u24 p u17
 have u31:=f fun p=>o440 g u6 u26 p
 have u32:=t fun p=>o639 g p u13 u28 u25
 have u33:=t fun p=>o779 g u13 u28 u25 p
 have u34:=t fun p=>o1304 g u18 u2 u30 p
 have u35:=t fun p=>o842 g u0 u31 p u1
 have u36:=t fun p=>o860 g u32 p a1 u8
 have u37:=t fun p=>o1439 g u33 u10 u7 p
 have u38:=f fun p=>o502 g p u34 u23
 have u39:=f fun p=>o575 g p u35 u37
 have u40:=t fun p=>o717 g u3 p u38 u29
 have u41:=t fun p=>o1236 g u27 u22 p u39
 o316 g u36 u40 u41
private lemma r220 (g:Ctx):F g 2 3 4→False:=
 fun a0=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>r170 g p
 have u9:=f fun p=>r193 g p
 have u10:=f fun p=>r218 g p a0
 have u11:=t fun p=>r219 g p a0
 have u12:=f fun p=>o37 g u3 a0 p
 have u13:=f fun p=>o247 g u0 u4 p
 have u14:=f fun p=>o521 g p u5 u2
 have u15:=f fun p=>o543 g u5 u2 p
 have u16:=t fun p=>o1370 g u5 u2 p u4
 have u17:=t fun p=>o597 g p u3 a0 u9
 have u18:=t fun p=>o698 g u3 a0 u9 p
 have u19:=t fun p=>o700 g u3 a0 u9 p
 have u20:=t fun p=>o701 g u3 a0 u9 p
 have u21:=t fun p=>o702 g u3 a0 u9 p
 have u22:=t fun p=>o851 g p u10 u8 u1
 have u23:=t fun p=>o251 g u13 p u2
 have u24:=t fun p=>o846 g u13 p u8 u1
 have u25:=t fun p=>o697 g u3 a0 p u14
 have u26:=f fun p=>o1433 g p u15 u8 u1
 have u27:=t fun p=>o1307 g u18 u2 p u4
 have u28:=t fun p=>o176 g u19 u6 p
 have u29:=f fun p=>o491 g u11 p u22
 have u30:=f fun p=>o525 g u18 p u22
 have u31:=f fun p=>o442 g u7 p u23
 have u32:=f fun p=>o478 g u25 p u16
 have u33:=f fun p=>o440 g u7 u27 p
 have u34:=t fun p=>o732 g u12 p u29 u26
 have u35:=t fun p=>o1363 g u21 u29 u26 p
 have u36:=t fun p=>o1346 g u20 u31 p u26
 have u37:=t fun p=>o1304 g u18 u2 u32 p
 have u38:=t fun p=>o842 g u0 u33 p u1
 have u39:=t fun p=>o1439 g u35 u10 u8 p
 have u40:=f fun p=>o560 g p u36 u22
 have u41:=f fun p=>o462 g p u37 u24
 have u42:=f fun p=>o502 g p u37 u24
 have u43:=f fun p=>o575 g p u38 u39
 have u44:=t fun p=>o717 g u3 p u42 u40
 have u45:=t fun p=>o1148 g u34 u28 p u43
 have u46:=t fun p=>o1227 g u11 u28 p u43
 have u47:=f fun p=>o295 g u17 p u45
 have u48:=f fun p=>o316 g p u44 u46
 have u49:=f fun p=>o979 g p u47 u41 u40
 have u50:=f fun p=>o860 g p u48 a0 u9
 o639 g u50 u49 u30 u26
private lemma r221 (g:Ctx):F g 10 11 12→False:=
 fun a0=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=t fun p=>r220 g p
 have u10:=f fun p=>o247 g u0 u3 p
 have u11:=f fun p=>o521 g p u4 u2
 have u12:=f fun p=>o543 g u4 u2 p
 have u13:=t fun p=>o1370 g u4 u2 p u3
 have u14:=t fun p=>o825 g p a0 u7 u1
 have u15:=t fun p=>o851 g p a0 u7 u1
 have u16:=t fun p=>o846 g u10 p u7 u1
 have u17:=f fun p=>o1433 g p u12 u7 u1
 have u18:=t fun p=>o1224 g u14 p u0 u3
 have u19:=f fun p=>o540 g u4 p u15
 have u20:=f fun p=>o447 g u6 p u16
 have u21:=t fun p=>o795 g u8 p u19 u17
 have u22:=f fun p=>o343 g p u21 u2
 have u23:=f fun p=>o433 g p u21 u2
 have u24:=t fun p=>o1307 g u21 u2 p u3
 have u25:=f fun p=>o322 g p u6 u24
 have u26:=f fun p=>o351 g p u6 u24
 have u27:=f fun p=>o393 g u9 p u24
 have u28:=f fun p=>o440 g u6 u24 p
 have u29:=f fun p=>o24 g u25 u22 p
 have u30:=f fun p=>o1200 g p u2 u27 u20
 have u31:=t fun p=>o842 g u0 u28 p u1
 have u32:=t fun p=>o665 g u29 p u19 u17
 have u33:=t fun p=>o677 g p u30 u19 u17
 have u34:=t fun p=>o751 g p u30 u19 u17
 have u35:=t fun p=>o814 g u30 u19 u17 p
 have u36:=t fun p=>o863 g u33 p u26 u23
 have u37:=t fun p=>o865 g u33 u25 p u11
 have u38:=t fun p=>o1439 g u35 a0 u7 p
 have u39:=f fun p=>o424 g u37 p u13
 have u40:=f fun p=>o575 g p u31 u38
 have u41:=t fun p=>o1304 g u21 u2 u39 p
 have u42:=t fun p=>o1152 g u32 u5 p u40
 have u43:=f fun p=>o462 g p u41 u16
 have u44:=f fun p=>o295 g u36 p u42
 o959 g u34 u18 u44 u43
private lemma r222 (g:Ctx):T g 4 7 8→F g 7 10 11→T g 12 13 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=t fun p=>o1449 g p
 have u4:=t fun p=>o1450 g p
 have u5:=t fun p=>o1451 g p
 have u6:=f fun p=>r170 g p
 have u7:=t fun p=>r220 g p
 have u8:=f fun p=>o543 g u3 u2 p
 have u9:=f fun p=>o439 g u5 a0 p
 have u10:=f fun p=>o393 g u7 p a0
 have u11:=t fun p=>o822 g p u8 u6 u1
 have u12:=f fun p=>o245 g u0 u9 p
 have u13:=t fun p=>o1393 g u4 u0 u9 p
 have u14:=t fun p=>o1220 g u11 u10 p a1
 have u15:=f fun p=>o592 g u13 p a2
 have u16:=f fun p=>o445 g u5 u14 p
 o845 g u12 u16 u15 u1
private lemma r223 (g:Ctx):F g 2 5 7→F g 1 2 5→T g 12 13 15→False:=
 fun a0 a1 a2=>
 have u0:=t fun p=>o1443 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=f fun p=>r170 g p
 have u6:=f fun p=>r193 g p
 have u7:=f fun p=>r216 g p
 have u8:=t fun p=>r221 g p
 have u9:=f fun p=>o543 g u4 u2 p
 have u10:=f fun p=>o585 g u0 p u8
 have u11:=t fun p=>o781 g p u9 u5 u1
 have u12:=t fun p=>o822 g p u9 u5 u1
 have u13:=t fun p=>o67 g p u10 u11
 have u14:=t fun p=>o1012 g u13 a1 a0 p
 have u15:=f fun p=>o561 g u14 p u8
 have u16:=f fun p=>r222 g p u15 a2
 have u17:=t fun p=>o1219 g u12 p u16 u3
 have u18:=f fun p=>o1307 g p u2 u16 u3
 have u19:=f fun p=>o957 g p u17 a1 a0
 o745 g u19 u6 u18 u7
private lemma r224 (g:Ctx):F g 4 7 8→F g 1 2 7→F g 2 7 10→F g 10 12 13→F g 7 8 12→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1451 g p
 have u5:=f fun p=>r170 g p
 have u6:=f fun p=>r193 g p
 have u7:=f fun p=>r216 g p
 have u8:=t fun p=>r221 g p
 have u9:=f fun p=>o1391 g u2 p u0 a4
 have u10:=f fun p=>o1307 g p u2 a0 u3
 have u11:=f fun p=>o49 g p u4 a1
 have u12:=f fun p=>o1392 g p u8 u0 a4
 have u13:=t fun p=>o822 g p u9 u5 u1
 have u14:=f fun p=>o123 g u6 u10 p
 have u15:=t fun p=>o745 g p u6 u10 u7
 have u16:=t fun p=>o729 g u11 p u10 u7
 have u17:=t fun p=>o1218 g u13 u6 p u12
 have u18:=t fun p=>o1219 g u13 p a0 u3
 have u19:=f fun p=>o121 g u14 u10 p
 have u20:=f fun p=>o435 g u16 u17 p
 have u21:=f fun p=>o301 g p u15 u18
 have u22:=t fun p=>o818 g p u20 a3 u1
 have u23:=t fun p=>o622 g u21 p u19 u7
 o984 g u23 u22 a1 a2
private lemma r225 (g:Ctx):F g 4 6 9→F g 5 7 11→F g 4 7 10→F g 10 12 13→T g 4 7 8→F g 1 4 6→F g 1 2 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1451 g p
 have u6:=f fun p=>r170 g p
 have u7:=f fun p=>r193 g p
 have u8:=f fun p=>r216 g p
 have u9:=t fun p=>r220 g p
 have u10:=t fun p=>r221 g p
 have u11:=f fun p=>o453 g p u4 u2
 have u12:=f fun p=>o543 g u4 u2 p
 have u13:=t fun p=>o1370 g u4 u2 p u3
 have u14:=t fun p=>o105 g u5 a4 p
 have u15:=f fun p=>o322 g p u5 a4
 have u16:=f fun p=>o440 g u5 a4 p
 have u17:=f fun p=>o123 g u7 a0 p
 have u18:=t fun p=>o632 g p a5 a0 u8
 have u19:=t fun p=>o729 g a6 p a0 u8
 have u20:=t fun p=>o745 g p u7 a0 u8
 have u21:=f fun p=>o393 g u9 p a4
 have u22:=t fun p=>o781 g p u12 u6 u1
 have u23:=t fun p=>o822 g p u12 u6 u1
 have u24:=t fun p=>o104 g u14 a4 p
 have u25:=f fun p=>o1392 g p u10 u0 u16
 have u26:=f fun p=>o121 g u17 a0 p
 have u27:=t fun p=>o2 g p u15 u18
 have u28:=t fun p=>o91 g p u11 u19
 have u29:=t fun p=>o1220 g u23 u21 a2 p
 have u30:=t fun p=>o1059 g u22 a5 p u25
 have u31:=f fun p=>o298 g u27 p u24
 have u32:=f fun p=>o424 g u28 p u13
 have u33:=f fun p=>o474 g p u29 u10
 have u34:=f fun p=>o435 g u19 u30 p
 have u35:=t fun p=>o1215 g u23 p u32 a1
 have u36:=t fun p=>o818 g p u34 a3 u1
 have u37:=f fun p=>o300 g p u20 u35
 have u38:=f fun p=>o984 g p u36 u31 u33
 o622 g u37 u38 u26 u8
private lemma r226 (g:Ctx):T g 2 5 8→T g 0 1 2→T g 12 13 15→F g 7 8 12→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>r170 g p
 have u9:=f fun p=>r193 g p
 have u10:=f fun p=>r216 g p
 have u11:=t fun p=>r220 g p
 have u12:=t fun p=>r221 g p
 have u13:=f fun p=>o295 g a1 p a0
 have u14:=f fun p=>o1391 g u3 p u0 a3
 have u15:=f fun p=>o247 g u0 u4 p
 have u16:=f fun p=>o453 g p u5 u3
 have u17:=f fun p=>o521 g p u5 u3
 have u18:=t fun p=>o1370 g u5 u3 p u4
 have u19:=f fun p=>o292 g a1 p u7
 have u20:=f fun p=>o585 g u1 p u12
 have u21:=f fun p=>o1392 g p u12 u0 a3
 have u22:=t fun p=>r223 g p u13 a2
 have u23:=t fun p=>o781 g p u14 u8 u2
 have u24:=t fun p=>o822 g p u14 u8 u2
 have u25:=t fun p=>o846 g u15 p u8 u2
 have u26:=t fun p=>o109 g a0 u18 p
 have u27:=t fun p=>o256 g p u20 u3
 have u28:=f fun p=>o454 g u22 u18 p
 have u29:=t fun p=>o67 g p u20 u23
 have u30:=t fun p=>o1218 g u24 u9 p u21
 have u31:=f fun p=>o462 g u22 p u25
 have u32:=f fun p=>o298 g a1 p u26
 have u33:=f fun p=>o245 g u0 u28 p
 have u34:=t fun p=>o1393 g u6 u0 u28 p
 have u35:=f fun p=>o592 g u34 p a2
 have u36:=t fun p=>o845 g u33 p u35 u2
 have u37:=f fun p=>o445 g u7 p u36
 have u38:=f fun p=>o460 g u22 p u36
 have u39:=t fun p=>o1371 g u5 u3 u38 p
 have u40:=f fun p=>o474 g p u39 u12
 have u41:=f fun p=>o989 g p u30 u32 u40
 have u42:=t fun p=>r224 g p u32 u40 u35 a3
 have u43:=f fun p=>o322 g p u7 u42
 have u44:=f fun p=>o393 g u11 p u42
 have u45:=t fun p=>r225 g p u31 u37 u35 u42 u41 u19
 have u46:=f fun p=>o21 g p u11 u43
 have u47:=f fun p=>o1175 g p u27 u44 u37
 have u48:=t fun p=>o1301 g u45 u27 p u38
 have u49:=t fun p=>o657 g u46 p u47 u10
 have u50:=f fun p=>o424 g p u48 u18
 have u51:=t fun p=>o76 g p u16 u49
 have u52:=f fun p=>o954 g p u19 u50 u17
 have u53:=f fun p=>o400 g u51 p u18
 have u54:=t fun p=>o622 g p u52 u47 u10
 have u55:=t fun p=>o1016 g u29 p u53 u38
 o855 g u54 u55 u43 u50
private lemma r227 (g:Ctx):T g 0 1 2→F g 5 8 12→T g 12 13 15→F g 7 8 12→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1447 g p
 have u4:=t fun p=>o1449 g p
 have u5:=t fun p=>o1450 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=f fun p=>r216 g p
 have u10:=f fun p=>r226 g p a0 a2 a3
 have u11:=t fun p=>o842 g u0 a3 p u1
 have u12:=f fun p=>o1391 g u2 p u0 a3
 have u13:=t fun p=>o209 g u4 u5 p
 have u14:=t fun p=>o1394 g u5 u0 u3 p
 have u15:=f fun p=>o292 g a0 p u6
 have u16:=f fun p=>o534 g p u11 a2
 have u17:=t fun p=>o781 g p u12 u7 u1
 have u18:=f fun p=>o554 g u13 p a2
 have u19:=f fun p=>o235 g p u14 a1
 have u20:=f fun p=>o194 g p u14 u16
 have u21:=t fun p=>o803 g u8 p u18 u1
 have u22:=t fun p=>o1042 g u17 u15 p u20
 have u23:=f fun p=>o1146 g p u21 u10 a1
 have u24:=f fun p=>o95 g u22 p u10
 have u25:=t fun p=>o729 g u15 u23 p u9
 o1305 g u25 u2 u24 u19
private lemma r228 (g:Ctx):T g 4 7 8→F g 4 6 9→F g 0 1 2→T g 12 13 15→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=f fun p=>r216 g p
 have u10:=t fun p=>r221 g p
 have u11:=t fun p=>r222 g a0 p a3
 have u12:=f fun p=>o521 g p u5 u3
 have u13:=f fun p=>o543 g u5 u3 p
 have u14:=t fun p=>o1370 g u5 u3 p u4
 have u15:=f fun p=>o322 g p u6 a0
 have u16:=f fun p=>o351 g p u6 a0
 have u17:=f fun p=>o440 g u6 a0 p
 have u18:=t fun p=>o669 g p u8 a1 u9
 have u19:=f fun p=>o585 g u1 p u10
 have u20:=f fun p=>o561 g p u11 u10
 have u21:=t fun p=>o822 g p u13 u7 u2
 have u22:=t fun p=>o663 g u15 p a1 u9
 have u23:=t fun p=>o612 g a2 u16 p u12
 have u24:=f fun p=>o1392 g p u10 u0 u17
 have u25:=t fun p=>o152 g p u19 u21
 have u26:=f fun p=>o424 g u23 p u14
 have u27:=t fun p=>o1218 g u21 u8 p u24
 r201 g u20 u18 a2 u25 u26 u27 u22
private lemma r229 (g:Ctx):F g 4 6 9→F g 0 1 2→T g 12 13 15→F g 5 8 11→False:=
 fun a0 a1 a2 a3=>
 have u0:=t fun p=>o1443 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=f fun p=>r216 g p
 have u10:=t fun p=>r221 g p
 have u11:=f fun p=>r228 g p a0 a1 a2
 have u12:=f fun p=>o543 g u5 u2 p
 have u13:=t fun p=>o1370 g u5 u2 p u4
 have u14:=t fun p=>o209 g u5 u6 p
 have u15:=t fun p=>o669 g p u8 a0 u9
 have u16:=f fun p=>o1278 g p u8 a0 u9
 have u17:=f fun p=>o585 g u0 p u10
 have u18:=t fun p=>o822 g p u12 u7 u1
 have u19:=f fun p=>o161 g p u13 u11
 have u20:=f fun p=>o554 g u14 p a2
 have u21:=t fun p=>o607 g a1 u3 p u16
 have u22:=t fun p=>o152 g p u17 u18
 have u23:=t fun p=>o1219 g u18 p u11 u4
 have u24:=t fun p=>o1216 g u18 p u19 a3
 have u25:=t fun p=>o803 g u8 p u20 u1
 have u26:=t fun p=>o1121 g u21 u18 p u4
 have u27:=f fun p=>o334 g u15 u23 p
 have u28:=t fun p=>o875 g u15 u23 a1 p
 have u29:=t fun p=>o857 g u15 u24 a1 p
 have u30:=f fun p=>o355 g u28 u26 p
 have u31:=f fun p=>o353 g u29 p u13
 have u32:=t fun p=>o1331 g u25 u11 u30 p
 have u33:=t fun p=>o1100 g u21 u22 u31 p
 have u34:=f fun p=>o592 g u32 p a2
 have u35:=f fun p=>o561 g u33 p u10
 have u36:=t fun p=>o835 g u27 p u34 u1
 have u37:=t fun p=>o1122 g u21 u18 p u35
 o358 g u28 u37 u36
private lemma r230 (g:Ctx):T g 8 12 13→T g 12 13 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>r170 g p
 have u9:=t fun p=>r220 g p
 have u10:=t fun p=>r221 g p
 have u11:=f fun p=>o575 g p a0 a1
 have u12:=f fun p=>o580 g p a0 a1
 have u13:=f fun p=>o521 g p u5 u3
 have u14:=f fun p=>o543 g u5 u3 p
 have u15:=t fun p=>o1370 g u5 u3 p u4
 have u16:=t fun p=>o1394 g u6 u0 u4 p
 have u17:=f fun p=>o585 g u1 p u10
 have u18:=f fun p=>r227 g p u11 a1 u12
 have u19:=t fun p=>o822 g p u14 u8 u2
 have u20:=f fun p=>o235 g p u16 u11
 have u21:=t fun p=>o152 g p u17 u19
 have u22:=t fun p=>r229 g p u18 a1 u20
 have u23:=t fun p=>o1305 g u22 u3 p u20
 have u24:=t fun p=>o1307 g u22 u3 p u4
 have u25:=f fun p=>o388 g u9 p u23
 have u26:=f fun p=>o351 g p u7 u24
 have u27:=t fun p=>r222 g u24 p a1
 have u28:=t fun p=>o612 g u18 u26 p u13
 have u29:=f fun p=>o561 g p u27 u10
 have u30:=f fun p=>o424 g u28 p u15
 o1182 g u21 u25 u30 u29
private lemma r231 (g:Ctx):T g 0 1 2→T g 12 13 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1450 g p
 have u7:=t fun p=>o1451 g p
 have u8:=f fun p=>r170 g p
 have u9:=f fun p=>r193 g p
 have u10:=f fun p=>r216 g p
 have u11:=t fun p=>r220 g p
 have u12:=t fun p=>r221 g p
 have u13:=f fun p=>r230 g p a1
 have u14:=f fun p=>o247 g u0 u4 p
 have u15:=f fun p=>o543 g u5 u3 p
 have u16:=t fun p=>o1370 g u5 u3 p u4
 have u17:=t fun p=>o209 g u5 u6 p
 have u18:=f fun p=>o292 g a0 p u7
 have u19:=t fun p=>o72 g u11 u7 p
 have u20:=f fun p=>o585 g u1 p u12
 have u21:=t fun p=>o842 g u0 p u13 u2
 have u22:=f fun p=>o246 g u14 u4 p
 have u23:=t fun p=>o822 g p u15 u8 u2
 have u24:=f fun p=>o554 g u17 p a1
 have u25:=t fun p=>o256 g p u20 u3
 have u26:=f fun p=>o414 g u19 p u21
 have u27:=f fun p=>o440 g u7 p u21
 have u28:=f fun p=>o455 g p u16 u21
 have u29:=t fun p=>o1217 g u23 u9 p u22
 have u30:=t fun p=>o803 g u9 p u24 u2
 have u31:=t fun p=>o207 g u5 u25 p
 have u32:=f fun p=>o1307 g p u3 u27 u4
 have u33:=t fun p=>r223 g u28 p a1
 have u34:=f fun p=>o549 g u31 p u12
 have u35:=t fun p=>o729 g u18 p u32 u10
 have u36:=f fun p=>o295 g a0 u33 p
 have u37:=f fun p=>o296 g a0 u33 p
 have u38:=t fun p=>o1218 g u23 u9 p u34
 have u39:=f fun p=>o430 g u35 u29 p
 have u40:=t fun p=>o1147 g u35 u30 u37 p
 have u41:=t fun p=>o1104 g u35 u38 u36 p
 have u42:=f fun p=>o577 g u40 p a1
 have u43:=f fun p=>o571 g u41 p u12
 have u44:=t fun p=>o848 g u39 p u42 u2
 have u45:=t fun p=>o1222 g u23 u26 p u43
 o556 g u16 u45 u44
private lemma r232 (g:Ctx):T g 12 13 15→False:=
 fun a0=>
 have u0:=f fun p=>o1440 g p
 have u1:=f fun p=>o1444 g p
 have u2:=t fun p=>o1445 g p
 have u3:=f fun p=>o1446 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=f fun p=>r216 g p
 have u10:=f fun p=>r230 g p a0
 have u11:=f fun p=>r231 g p a0
 have u12:=f fun p=>o543 g u5 u2 p
 have u13:=t fun p=>o842 g u0 p u10 u1
 have u14:=t fun p=>o822 g p u12 u7 u1
 have u15:=f fun p=>o440 g u6 p u13
 have u16:=t fun p=>o1219 g u14 p u15 u4
 have u17:=f fun p=>o1307 g p u2 u15 u4
 have u18:=t fun p=>o669 g p u8 u17 u9
 have u19:=f fun p=>o1278 g p u8 u17 u9
 have u20:=t fun p=>o875 g u18 u16 u11 p
 have u21:=t fun p=>o607 g u11 u3 p u19
 have u22:=f fun p=>o356 g u20 p u13
 o1121 g u21 u14 u22 u4
private lemma r233 (g:Ctx):False:=
 have u0:=f fun p=>o1440 g p
 have u1:=t fun p=>o1443 g p
 have u2:=f fun p=>o1444 g p
 have u3:=t fun p=>o1445 g p
 have u4:=f fun p=>o1447 g p
 have u5:=t fun p=>o1449 g p
 have u6:=t fun p=>o1451 g p
 have u7:=f fun p=>r170 g p
 have u8:=f fun p=>r193 g p
 have u9:=f fun p=>r216 g p
 have u10:=t fun p=>r220 g p
 have u11:=t fun p=>r221 g p
 have u12:=f fun p=>r232 g p
 have u13:=f fun p=>o247 g u0 u4 p
 have u14:=f fun p=>o521 g p u5 u3
 have u15:=f fun p=>o543 g u5 u3 p
 have u16:=t fun p=>o1370 g u5 u3 p u4
 have u17:=f fun p=>o585 g u1 p u11
 have u18:=t fun p=>o846 g u13 p u7 u2
 have u19:=t fun p=>o822 g p u15 u7 u2
 have u20:=f fun p=>o1438 g p u15 u7 u12
 have u21:=t fun p=>o256 g p u17 u3
 have u22:=f fun p=>o447 g u6 p u18
 have u23:=t fun p=>o1221 g u19 p u0 u4
 have u24:=t fun p=>o797 g u8 p u9 u20
 have u25:=f fun p=>o342 g p u24 u21
 have u26:=f fun p=>o432 g p u24 u21
 have u27:=t fun p=>o1307 g u24 u3 p u4
 have u28:=f fun p=>o322 g p u6 u27
 have u29:=f fun p=>o351 g p u6 u27
 have u30:=f fun p=>o393 g u10 p u27
 have u31:=f fun p=>o439 g u6 u27 p
 have u32:=f fun p=>o24 g u28 u25 p
 have u33:=f fun p=>o1200 g p u3 u30 u22
 have u34:=t fun p=>o1390 g u3 u0 u31 p
 have u35:=t fun p=>o666 g u32 p u9 u20
 have u36:=t fun p=>o679 g p u33 u9 u20
 have u37:=t fun p=>o752 g p u33 u9 u20
 have u38:=f fun p=>o571 g p u34 u11
 have u39:=t fun p=>o863 g u36 p u29 u26
 have u40:=t fun p=>o865 g u36 u28 p u14
 have u41:=t fun p=>o1110 g u35 u21 p u38
 have u42:=f fun p=>o424 g u40 p u16
 have u43:=f fun p=>o295 g u39 p u41
 have u44:=t fun p=>o1304 g u24 u3 u42 p
 have u45:=t fun p=>o959 g u37 u23 u43 p
 o462 g u45 u44 u18

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  by_contra hnc
  exact r233 ⟨h, mono_of_packet hp, hnc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1.main
