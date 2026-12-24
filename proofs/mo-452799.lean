import OMAStatements.S_mo_452799

open OMA.S_mo_452799

namespace OMA.P_mo_452799

def afterInsertion : Configuration :=
  [(0, [(0, 2), (1, 1), (2, 1), (3, 1)]),
   (1, [(0, 3), (1, 0), (2, 0), (3, 0)]),
   (2, [(1, 3), (2, 3), (3, 3), (4, 0)]),
   (3, [(1, 2), (2, 2), (3, 2), (4, 1)])]

def afterFirstFlip : Configuration :=
  [(1, [(0, 3), (1, 4), (2, 5), (3, 6)]),
   (3, [(1, 4), (2, 5), (3, 6), (4, 1)]),
   (4, [(0, 3), (2, 5), (3, 6), (4, 1)]),
   (5, [(0, 3), (1, 4), (3, 6), (4, 1)]),
   (6, [(0, 3), (1, 4), (2, 5), (4, 1)])]

def afterSecondFlip : Configuration :=
  [(4, [(0, 7), (2, 5), (3, 6), (4, 7)]),
   (5, [(0, 8), (1, 4), (3, 6), (4, 8)]),
   (6, [(0, 9), (1, 4), (2, 5), (4, 9)]),
   (7, [(0, 4), (2, 8), (3, 9), (4, 4)]),
   (8, [(0, 5), (1, 7), (3, 9), (4, 5)]),
   (9, [(0, 6), (1, 7), (2, 8), (4, 6)])]

def afterThirdFlip : Configuration :=
  [(5, [(0, 8), (1, 11), (3, 11), (4, 8)]),
   (7, [(0, 10), (2, 8), (3, 9), (4, 12)]),
   (8, [(0, 5), (1, 7), (3, 9), (4, 5)]),
   (9, [(0, 10), (1, 7), (2, 8), (4, 12)]),
   (10, [(1, 7), (2, 11), (3, 9), (4, 12)]),
   (11, [(0, 10), (1, 5), (3, 5), (4, 12)]),
   (12, [(0, 10), (1, 7), (2, 11), (3, 9)])]

def afterUnflip : Configuration :=
  [(5, [(0, 8), (1, 11), (3, 11), (4, 8)]),
   (8, [(0, 5), (1, 13), (3, 9), (4, 5)]),
   (9, [(0, 14), (1, 14), (2, 8), (4, 14)]),
   (11, [(0, 13), (1, 5), (3, 5), (4, 13)]),
   (13, [(0, 11), (1, 8), (3, 14), (4, 11)]),
   (14, [(0, 9), (1, 9), (2, 13), (4, 9)])]

theorem insertStep : Move initial afterInsertion :=
  Move.insert (a := 1) (b := 2) (c := 3) (x := 4)
    (i := 0) (j := 1) (k := 2) (l := 3) (by decide +kernel)

theorem firstFlip : Move afterInsertion afterFirstFlip :=
  Move.flip (a := 1) (b := 2) (c := 3) (d := 0) (e := 4)
    (i := 0) (j := 2) (k := 6) (l := 5) (m := 4) (by decide +kernel)

theorem secondFlip : Move afterFirstFlip afterSecondFlip :=
  Move.flip (a := 1) (b := 2) (c := 3) (d := 0) (e := 4)
    (i := 1) (j := 3) (k := 9) (l := 8) (m := 7) (by decide +kernel)

theorem thirdFlip : Move afterSecondFlip afterThirdFlip :=
  Move.flip (a := 0) (b := 2) (c := 4) (d := 1) (e := 3)
    (i := 6) (j := 4) (k := 12) (l := 11) (m := 10) (by decide +kernel)

theorem unflipStep : Move afterThirdFlip afterUnflip :=
  Move.unflip (a := 0) (b := 1) (c := 4) (d := 3) (e := 2)
    (i := 13) (j := 14) (k := 12) (l := 7) (m := 10) (by decide +kernel)

theorem removeStep : Move afterUnflip target :=
  Move.remove (a := 0) (b := 1) (c := 4) (x := 2)
    (i := 8) (j := 13) (k := 9) (l := 14) (by decide +kernel)

end OMA.P_mo_452799

open OMA.P_mo_452799 in
theorem OMA.solution : type_of% @OMA.S_mo_452799.main := by
  exact (((((Relation.ReflTransGen.single insertStep).tail firstFlip).tail secondFlip).tail
    thirdFlip).tail unflipStep).tail removeStep
