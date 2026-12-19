import OMAStatements.S_mo_294278
import Mathlib

namespace E15d

def Rt : Fin 48 → Fin 4 → ℤ := ![![0, 2, -2, 0],
  ![0, 0, 2, -2],
  ![0, 0, 0, 2],
  ![1, -1, -1, -1],
  ![-2, -2, 0, 0],
  ![-2, 0, -2, 0],
  ![-2, 0, 0, -2],
  ![-2, 0, 0, 0],
  ![-2, 0, 0, 2],
  ![-2, 0, 2, 0],
  ![-2, 2, 0, 0],
  ![-1, -1, -1, -1],
  ![-1, -1, -1, 1],
  ![-1, -1, 1, -1],
  ![-1, -1, 1, 1],
  ![-1, 1, -1, -1],
  ![-1, 1, -1, 1],
  ![-1, 1, 1, -1],
  ![-1, 1, 1, 1],
  ![0, -2, -2, 0],
  ![0, -2, 0, -2],
  ![0, -2, 0, 0],
  ![0, -2, 0, 2],
  ![0, -2, 2, 0],
  ![0, 0, -2, -2],
  ![0, 0, -2, 0],
  ![0, 0, -2, 2],
  ![0, 0, 0, -2],
  ![0, 0, 2, 0],
  ![0, 0, 2, 2],
  ![0, 2, 0, -2],
  ![0, 2, 0, 0],
  ![0, 2, 0, 2],
  ![0, 2, 2, 0],
  ![1, -1, -1, 1],
  ![1, -1, 1, -1],
  ![1, -1, 1, 1],
  ![1, 1, -1, -1],
  ![1, 1, -1, 1],
  ![1, 1, 1, -1],
  ![1, 1, 1, 1],
  ![2, -2, 0, 0],
  ![2, 0, -2, 0],
  ![2, 0, 0, -2],
  ![2, 0, 0, 0],
  ![2, 0, 0, 2],
  ![2, 0, 2, 0],
  ![2, 2, 0, 0]]

def Ct : Fin 48 → Fin 4 → ℤ := ![![0, 1, -1, 0],
  ![0, 0, 1, -1],
  ![0, 0, 0, 2],
  ![1, -1, -1, -1],
  ![-1, -1, 0, 0],
  ![-1, 0, -1, 0],
  ![-1, 0, 0, -1],
  ![-2, 0, 0, 0],
  ![-1, 0, 0, 1],
  ![-1, 0, 1, 0],
  ![-1, 1, 0, 0],
  ![-1, -1, -1, -1],
  ![-1, -1, -1, 1],
  ![-1, -1, 1, -1],
  ![-1, -1, 1, 1],
  ![-1, 1, -1, -1],
  ![-1, 1, -1, 1],
  ![-1, 1, 1, -1],
  ![-1, 1, 1, 1],
  ![0, -1, -1, 0],
  ![0, -1, 0, -1],
  ![0, -2, 0, 0],
  ![0, -1, 0, 1],
  ![0, -1, 1, 0],
  ![0, 0, -1, -1],
  ![0, 0, -2, 0],
  ![0, 0, -1, 1],
  ![0, 0, 0, -2],
  ![0, 0, 2, 0],
  ![0, 0, 1, 1],
  ![0, 1, 0, -1],
  ![0, 2, 0, 0],
  ![0, 1, 0, 1],
  ![0, 1, 1, 0],
  ![1, -1, -1, 1],
  ![1, -1, 1, -1],
  ![1, -1, 1, 1],
  ![1, 1, -1, -1],
  ![1, 1, -1, 1],
  ![1, 1, 1, -1],
  ![1, 1, 1, 1],
  ![1, -1, 0, 0],
  ![1, 0, -1, 0],
  ![1, 0, 0, -1],
  ![2, 0, 0, 0],
  ![1, 0, 0, 1],
  ![1, 0, 1, 0],
  ![1, 1, 0, 0]]

def Sg : Fin 48 → Fin 48 → Fin 48 := ![![23, 30, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11, 12, 15, 16, 13, 14, 17, 18, 19, 24, 25, 26, 0, 20, 21, 22, 27, 31, 32, 1, 28, 29, 33, 34, 37, 38, 35, 36, 39, 40, 42, 41, 43, 44, 45, 47, 46],
  ![30, 26, 28, 3, 4, 6, 5, 7, 9, 8, 10, 11, 13, 12, 14, 15, 17, 16, 18, 20, 19, 21, 23, 22, 24, 27, 1, 25, 2, 29, 0, 31, 33, 32, 35, 34, 36, 37, 39, 38, 40, 41, 43, 42, 44, 46, 45, 47],
  ![0, 29, 27, 34, 4, 5, 8, 7, 6, 9, 10, 12, 11, 14, 13, 16, 15, 18, 17, 19, 22, 21, 20, 23, 26, 25, 24, 2, 28, 1, 32, 31, 30, 33, 3, 36, 35, 38, 37, 40, 39, 41, 42, 45, 44, 43, 46, 47],
  ![0, 1, 34, 18, 4, 5, 6, 11, 19, 20, 24, 7, 12, 13, 21, 15, 25, 27, 3, 8, 9, 14, 22, 23, 10, 16, 26, 17, 35, 41, 30, 37, 42, 43, 2, 28, 36, 31, 38, 39, 44, 29, 32, 33, 40, 45, 46, 47],
  ![5, 1, 2, 3, 47, 0, 30, 31, 32, 33, 10, 37, 38, 39, 40, 15, 16, 17, 18, 42, 43, 44, 45, 46, 24, 25, 26, 27, 28, 29, 6, 7, 8, 9, 34, 35, 36, 11, 12, 13, 14, 41, 19, 20, 21, 22, 23, 4],
  ![47, 6, 2, 3, 23, 46, 1, 28, 29, 9, 33, 35, 36, 13, 14, 39, 40, 17, 18, 41, 20, 21, 22, 4, 43, 44, 45, 27, 7, 8, 30, 31, 32, 10, 34, 11, 12, 37, 38, 15, 16, 19, 42, 24, 25, 26, 5, 0],
  ![0, 46, 7, 3, 22, 26, 45, 2, 8, 29, 32, 34, 12, 36, 14, 38, 16, 40, 18, 19, 41, 21, 4, 23, 42, 25, 5, 44, 28, 9, 47, 31, 10, 33, 11, 35, 13, 37, 15, 39, 17, 20, 24, 43, 27, 6, 1, 30],
  ![0, 1, 2, 11, 41, 42, 43, 44, 45, 46, 47, 3, 34, 35, 36, 37, 38, 39, 40, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 12, 13, 14, 15, 16, 17, 18, 4, 5, 6, 7, 8, 9, 10],
  ![0, 9, 44, 12, 20, 24, 6, 27, 43, 1, 30, 11, 3, 13, 35, 15, 37, 17, 39, 19, 4, 21, 41, 23, 5, 25, 42, 7, 28, 46, 10, 31, 47, 33, 34, 14, 36, 16, 38, 18, 40, 22, 26, 8, 2, 45, 29, 32],
  ![10, 43, 2, 13, 19, 5, 24, 25, 26, 42, 0, 11, 12, 3, 34, 15, 16, 37, 38, 4, 20, 21, 22, 41, 6, 7, 8, 27, 44, 45, 30, 31, 32, 47, 14, 35, 36, 17, 18, 39, 40, 23, 9, 1, 28, 29, 46, 33],
  ![42, 1, 2, 15, 4, 19, 20, 21, 22, 23, 41, 11, 12, 13, 14, 3, 34, 35, 36, 5, 6, 7, 8, 9, 24, 25, 26, 27, 28, 29, 43, 44, 45, 46, 16, 17, 18, 37, 38, 39, 40, 10, 0, 30, 31, 32, 33, 47],
  ![0, 1, 12, 44, 29, 32, 33, 18, 8, 9, 10, 40, 2, 28, 14, 31, 16, 17, 7, 45, 46, 36, 22, 23, 47, 38, 26, 39, 13, 4, 30, 15, 5, 6, 34, 35, 21, 37, 25, 27, 11, 41, 42, 43, 3, 19, 20, 24],
  ![0, 4, 40, 3, 1, 30, 6, 17, 33, 9, 10, 27, 39, 13, 28, 15, 31, 7, 18, 43, 20, 35, 46, 23, 24, 37, 47, 11, 14, 29, 5, 16, 32, 8, 44, 21, 36, 25, 38, 12, 2, 41, 42, 19, 34, 45, 22, 26],
  ![6, 47, 14, 3, 26, 5, 0, 16, 8, 32, 10, 25, 12, 38, 2, 15, 7, 31, 18, 19, 42, 34, 22, 45, 24, 11, 4, 37, 40, 29, 30, 17, 9, 33, 21, 44, 36, 27, 13, 39, 28, 41, 20, 43, 35, 23, 46, 1],
  ![8, 1, 38, 21, 24, 5, 6, 15, 0, 30, 10, 11, 25, 27, 37, 7, 16, 17, 31, 19, 20, 3, 42, 43, 4, 12, 26, 13, 39, 47, 9, 18, 32, 33, 34, 35, 44, 14, 2, 28, 40, 41, 22, 23, 36, 45, 46, 29],
  ![45, 1, 16, 3, 4, 22, 23, 14, 8, 9, 29, 21, 12, 13, 7, 36, 2, 28, 18, 19, 20, 11, 5, 6, 41, 34, 26, 35, 17, 10, 46, 40, 32, 33, 25, 27, 15, 44, 38, 39, 31, 24, 42, 43, 37, 0, 30, 47],
  ![43, 10, 36, 25, 4, 20, 6, 13, 23, 9, 1, 11, 21, 7, 14, 27, 35, 17, 28, 19, 5, 12, 22, 8, 24, 3, 41, 15, 18, 29, 30, 39, 46, 33, 34, 16, 2, 37, 44, 31, 40, 26, 42, 0, 38, 45, 32, 47],
  ![0, 41, 18, 27, 4, 5, 19, 12, 8, 22, 26, 11, 7, 21, 14, 25, 16, 34, 2, 6, 20, 13, 9, 23, 24, 15, 10, 3, 36, 29, 42, 38, 32, 45, 17, 35, 28, 37, 31, 44, 40, 1, 30, 43, 39, 33, 46, 47],
  ![0, 1, 34, 18, 4, 5, 6, 11, 19, 20, 24, 7, 12, 13, 21, 15, 25, 27, 3, 8, 9, 14, 22, 23, 10, 16, 26, 17, 35, 41, 30, 37, 42, 43, 2, 28, 36, 31, 38, 39, 44, 29, 32, 33, 40, 45, 46, 47],
  ![0, 20, 2, 39, 9, 10, 6, 7, 8, 4, 5, 17, 18, 13, 14, 15, 16, 11, 12, 33, 1, 28, 29, 23, 30, 31, 32, 27, 21, 22, 24, 25, 26, 19, 40, 35, 36, 37, 38, 3, 34, 46, 47, 43, 44, 45, 41, 42],
  ![24, 33, 21, 38, 8, 5, 10, 7, 4, 9, 6, 16, 12, 18, 14, 15, 11, 17, 13, 26, 32, 2, 22, 29, 0, 25, 19, 31, 28, 23, 30, 27, 20, 1, 34, 40, 36, 37, 3, 39, 35, 45, 42, 47, 44, 41, 46, 43],
  ![19, 1, 2, 37, 10, 5, 6, 7, 8, 9, 4, 15, 16, 17, 18, 11, 12, 13, 14, 0, 30, 31, 32, 33, 24, 25, 26, 27, 28, 29, 20, 21, 22, 23, 38, 39, 40, 3, 34, 35, 36, 47, 42, 43, 44, 45, 46, 41],
  ![26, 23, 31, 3, 6, 5, 4, 7, 10, 9, 8, 11, 15, 13, 17, 12, 16, 14, 18, 24, 20, 27, 30, 1, 19, 25, 0, 21, 28, 33, 22, 2, 32, 29, 37, 35, 39, 34, 38, 36, 40, 43, 42, 41, 44, 47, 46, 45],
  ![23, 30, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11, 12, 15, 16, 13, 14, 17, 18, 19, 24, 25, 26, 0, 20, 21, 22, 27, 31, 32, 1, 28, 29, 33, 34, 37, 38, 35, 36, 39, 40, 42, 41, 43, 44, 45, 47, 46],
  ![32, 1, 25, 36, 4, 8, 9, 7, 5, 6, 10, 14, 12, 13, 11, 18, 16, 17, 15, 22, 23, 21, 19, 20, 29, 2, 26, 28, 27, 24, 33, 31, 0, 30, 34, 35, 3, 40, 38, 39, 37, 41, 45, 46, 44, 42, 43, 47],
  ![33, 24, 2, 35, 4, 9, 6, 7, 8, 5, 10, 13, 14, 11, 12, 17, 18, 15, 16, 23, 20, 21, 22, 19, 1, 28, 29, 27, 25, 26, 30, 31, 32, 0, 36, 3, 34, 39, 40, 37, 38, 41, 46, 43, 44, 45, 42, 47],
  ![30, 26, 28, 3, 4, 6, 5, 7, 9, 8, 10, 11, 13, 12, 14, 15, 17, 16, 18, 20, 19, 21, 23, 22, 24, 27, 1, 25, 2, 29, 0, 31, 33, 32, 35, 34, 36, 37, 39, 38, 40, 41, 43, 42, 44, 46, 45, 47],
  ![0, 29, 27, 34, 4, 5, 8, 7, 6, 9, 10, 12, 11, 14, 13, 16, 15, 18, 17, 19, 22, 21, 20, 23, 26, 25, 24, 2, 28, 1, 32, 31, 30, 33, 3, 36, 35, 38, 37, 40, 39, 41, 42, 45, 44, 43, 46, 47],
  ![33, 24, 2, 35, 4, 9, 6, 7, 8, 5, 10, 13, 14, 11, 12, 17, 18, 15, 16, 23, 20, 21, 22, 19, 1, 28, 29, 27, 25, 26, 30, 31, 32, 0, 36, 3, 34, 39, 40, 37, 38, 41, 46, 43, 44, 45, 42, 47],
  ![32, 1, 25, 36, 4, 8, 9, 7, 5, 6, 10, 14, 12, 13, 11, 18, 16, 17, 15, 22, 23, 21, 19, 20, 29, 2, 26, 28, 27, 24, 33, 31, 0, 30, 34, 35, 3, 40, 38, 39, 37, 41, 45, 46, 44, 42, 43, 47],
  ![26, 23, 31, 3, 6, 5, 4, 7, 10, 9, 8, 11, 15, 13, 17, 12, 16, 14, 18, 24, 20, 27, 30, 1, 19, 25, 0, 21, 28, 33, 22, 2, 32, 29, 37, 35, 39, 34, 38, 36, 40, 43, 42, 41, 44, 47, 46, 45],
  ![19, 1, 2, 37, 10, 5, 6, 7, 8, 9, 4, 15, 16, 17, 18, 11, 12, 13, 14, 0, 30, 31, 32, 33, 24, 25, 26, 27, 28, 29, 20, 21, 22, 23, 38, 39, 40, 3, 34, 35, 36, 47, 42, 43, 44, 45, 46, 41],
  ![24, 33, 21, 38, 8, 5, 10, 7, 4, 9, 6, 16, 12, 18, 14, 15, 11, 17, 13, 26, 32, 2, 22, 29, 0, 25, 19, 31, 28, 23, 30, 27, 20, 1, 34, 40, 36, 37, 3, 39, 35, 45, 42, 47, 44, 41, 46, 43],
  ![0, 20, 2, 39, 9, 10, 6, 7, 8, 4, 5, 17, 18, 13, 14, 15, 16, 11, 12, 33, 1, 28, 29, 23, 30, 31, 32, 27, 21, 22, 24, 25, 26, 19, 40, 35, 36, 37, 38, 3, 34, 46, 47, 43, 44, 45, 41, 42],
  ![0, 41, 18, 27, 4, 5, 19, 12, 8, 22, 26, 11, 7, 21, 14, 25, 16, 34, 2, 6, 20, 13, 9, 23, 24, 15, 10, 3, 36, 29, 42, 38, 32, 45, 17, 35, 28, 37, 31, 44, 40, 1, 30, 43, 39, 33, 46, 47],
  ![43, 10, 36, 25, 4, 20, 6, 13, 23, 9, 1, 11, 21, 7, 14, 27, 35, 17, 28, 19, 5, 12, 22, 8, 24, 3, 41, 15, 18, 29, 30, 39, 46, 33, 34, 16, 2, 37, 44, 31, 40, 26, 42, 0, 38, 45, 32, 47],
  ![45, 1, 16, 3, 4, 22, 23, 14, 8, 9, 29, 21, 12, 13, 7, 36, 2, 28, 18, 19, 20, 11, 5, 6, 41, 34, 26, 35, 17, 10, 46, 40, 32, 33, 25, 27, 15, 44, 38, 39, 31, 24, 42, 43, 37, 0, 30, 47],
  ![8, 1, 38, 21, 24, 5, 6, 15, 0, 30, 10, 11, 25, 27, 37, 7, 16, 17, 31, 19, 20, 3, 42, 43, 4, 12, 26, 13, 39, 47, 9, 18, 32, 33, 34, 35, 44, 14, 2, 28, 40, 41, 22, 23, 36, 45, 46, 29],
  ![6, 47, 14, 3, 26, 5, 0, 16, 8, 32, 10, 25, 12, 38, 2, 15, 7, 31, 18, 19, 42, 34, 22, 45, 24, 11, 4, 37, 40, 29, 30, 17, 9, 33, 21, 44, 36, 27, 13, 39, 28, 41, 20, 43, 35, 23, 46, 1],
  ![0, 4, 40, 3, 1, 30, 6, 17, 33, 9, 10, 27, 39, 13, 28, 15, 31, 7, 18, 43, 20, 35, 46, 23, 24, 37, 47, 11, 14, 29, 5, 16, 32, 8, 44, 21, 36, 25, 38, 12, 2, 41, 42, 19, 34, 45, 22, 26],
  ![0, 1, 12, 44, 29, 32, 33, 18, 8, 9, 10, 40, 2, 28, 14, 31, 16, 17, 7, 45, 46, 36, 22, 23, 47, 38, 26, 39, 13, 4, 30, 15, 5, 6, 34, 35, 21, 37, 25, 27, 11, 41, 42, 43, 3, 19, 20, 24],
  ![42, 1, 2, 15, 4, 19, 20, 21, 22, 23, 41, 11, 12, 13, 14, 3, 34, 35, 36, 5, 6, 7, 8, 9, 24, 25, 26, 27, 28, 29, 43, 44, 45, 46, 16, 17, 18, 37, 38, 39, 40, 10, 0, 30, 31, 32, 33, 47],
  ![10, 43, 2, 13, 19, 5, 24, 25, 26, 42, 0, 11, 12, 3, 34, 15, 16, 37, 38, 4, 20, 21, 22, 41, 6, 7, 8, 27, 44, 45, 30, 31, 32, 47, 14, 35, 36, 17, 18, 39, 40, 23, 9, 1, 28, 29, 46, 33],
  ![0, 9, 44, 12, 20, 24, 6, 27, 43, 1, 30, 11, 3, 13, 35, 15, 37, 17, 39, 19, 4, 21, 41, 23, 5, 25, 42, 7, 28, 46, 10, 31, 47, 33, 34, 14, 36, 16, 38, 18, 40, 22, 26, 8, 2, 45, 29, 32],
  ![0, 1, 2, 11, 41, 42, 43, 44, 45, 46, 47, 3, 34, 35, 36, 37, 38, 39, 40, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 12, 13, 14, 15, 16, 17, 18, 4, 5, 6, 7, 8, 9, 10],
  ![0, 46, 7, 3, 22, 26, 45, 2, 8, 29, 32, 34, 12, 36, 14, 38, 16, 40, 18, 19, 41, 21, 4, 23, 42, 25, 5, 44, 28, 9, 47, 31, 10, 33, 11, 35, 13, 37, 15, 39, 17, 20, 24, 43, 27, 6, 1, 30],
  ![47, 6, 2, 3, 23, 46, 1, 28, 29, 9, 33, 35, 36, 13, 14, 39, 40, 17, 18, 41, 20, 21, 22, 4, 43, 44, 45, 27, 7, 8, 30, 31, 32, 10, 34, 11, 12, 37, 38, 15, 16, 19, 42, 24, 25, 26, 5, 0],
  ![5, 1, 2, 3, 47, 0, 30, 31, 32, 33, 10, 37, 38, 39, 40, 15, 16, 17, 18, 42, 43, 44, 45, 46, 24, 25, 26, 27, 28, 29, 6, 7, 8, 9, 34, 35, 36, 11, 12, 13, 14, 41, 19, 20, 21, 22, 23, 4]]

def Cf : Fin 48 → Fin 4 → ℤ := ![![1, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 1],
  ![2, 3, 4, 2],
  ![1, 3, 4, 2],
  ![1, 2, 4, 2],
  ![1, 2, 3, 2],
  ![1, 2, 2, 2],
  ![1, 1, 2, 2],
  ![0, 1, 2, 2],
  ![1, 2, 3, 1],
  ![1, 2, 2, 1],
  ![1, 1, 2, 1],
  ![1, 1, 1, 1],
  ![0, 1, 2, 1],
  ![0, 1, 1, 1],
  ![0, 0, 1, 1],
  ![0, 0, 0, 1],
  ![1, 2, 2, 0],
  ![1, 1, 2, 0],
  ![1, 1, 1, 0],
  ![1, 1, 0, 0],
  ![1, 0, 0, 0],
  ![0, 1, 2, 0],
  ![0, 1, 1, 0],
  ![0, 1, 0, 0],
  ![0, 0, 1, 0],
  ![0, 1, 1, 0],
  ![0, 1, 2, 0],
  ![1, 1, 0, 0],
  ![1, 1, 1, 0],
  ![1, 1, 2, 0],
  ![1, 2, 2, 0],
  ![0, 0, 1, 1],
  ![0, 1, 1, 1],
  ![0, 1, 2, 1],
  ![1, 1, 1, 1],
  ![1, 1, 2, 1],
  ![1, 2, 2, 1],
  ![1, 2, 3, 1],
  ![0, 1, 2, 2],
  ![1, 1, 2, 2],
  ![1, 2, 2, 2],
  ![1, 2, 3, 2],
  ![1, 2, 4, 2],
  ![1, 3, 4, 2],
  ![2, 3, 4, 2]]

def Cfc : Fin 48 → Fin 4 → ℤ := ![![1, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 1],
  ![2, 3, 2, 1],
  ![1, 3, 2, 1],
  ![1, 2, 2, 1],
  ![2, 4, 3, 2],
  ![1, 2, 1, 1],
  ![1, 1, 1, 1],
  ![0, 1, 1, 1],
  ![2, 4, 3, 1],
  ![2, 4, 2, 1],
  ![2, 2, 2, 1],
  ![2, 2, 1, 1],
  ![0, 2, 2, 1],
  ![0, 2, 1, 1],
  ![0, 0, 1, 1],
  ![0, 0, 0, 1],
  ![1, 2, 1, 0],
  ![1, 1, 1, 0],
  ![2, 2, 1, 0],
  ![1, 1, 0, 0],
  ![1, 0, 0, 0],
  ![0, 1, 1, 0],
  ![0, 2, 1, 0],
  ![0, 1, 0, 0],
  ![0, 0, 1, 0],
  ![0, 2, 1, 0],
  ![0, 1, 1, 0],
  ![1, 1, 0, 0],
  ![2, 2, 1, 0],
  ![1, 1, 1, 0],
  ![1, 2, 1, 0],
  ![0, 0, 1, 1],
  ![0, 2, 1, 1],
  ![0, 2, 2, 1],
  ![2, 2, 1, 1],
  ![2, 2, 2, 1],
  ![2, 4, 2, 1],
  ![2, 4, 3, 1],
  ![0, 1, 1, 1],
  ![1, 1, 1, 1],
  ![1, 2, 1, 1],
  ![2, 4, 3, 2],
  ![1, 2, 2, 1],
  ![1, 3, 2, 1],
  ![2, 3, 2, 1]]

def Sn : Fin 48 → ℤ := ![1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
theorem H1 : ∀ i, ∑ k, Rt i k * Ct i k = 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem H2 : ∀ i j k, 2 * Rt (Sg i j) k = 2 * Rt j k - (∑ m, Rt j m * Ct i m) * Rt i k := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem H3 : ∀ i j k, 2 * Ct (Sg i j) k = 2 * Ct j k - (∑ m, Rt i m * Ct j m) * Ct i k := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem H4 : ∀ i j, Sg i (Sg i j) = j := by decide +kernel

set_option maxRecDepth 100000 in
theorem H5 : ∀ i j, i ≠ j → ∃ k, Rt i k ≠ Rt j k := by decide +kernel

set_option maxRecDepth 100000 in
theorem H5c : ∀ i j, i ≠ j → ∃ k, Ct i k ≠ Ct j k := by decide +kernel

set_option maxRecDepth 100000 in
theorem H6 : ∀ i j, (∑ m, Rt i m * Ct j m) % 2 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem H7 : ∀ i j, (∀ k, Rt i k = Rt j k) ∨ (∀ k, Rt i k = - Rt j k) ∨
    ∃ k l, Rt i k * Rt j l - Rt i l * Rt j k ≠ 0 := by decide +kernel

def sm (a : Fin 4) : Fin 48 := Fin.castLE (by norm_num) a

set_option maxRecDepth 100000 in
theorem H8 : ∀ i k, Sn i * Rt i k = ∑ a : Fin 4, Cf i a * Rt (sm a) k := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem H8c : ∀ i k, Sn i * Ct i k = ∑ a : Fin 4, Cfc i a * Ct (sm a) k := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem H9 : ∀ i a, 0 ≤ Cf i a ∧ 0 ≤ Cfc i a := by decide +kernel

set_option maxRecDepth 100000 in
theorem H10 : ∀ i, Sn i = 1 ∨ Sn i = -1 := by decide +kernel


abbrev V := Fin 4 → ℝ

noncomputable def cv (c : Fin 4 → ℝ) : Module.Dual ℝ V := ∑ k, c k • LinearMap.proj k

theorem cv_apply (c : Fin 4 → ℝ) (x : V) : cv c x = ∑ k, c k * x k := by
  simp [cv]

noncomputable def rv (i : Fin 48) : V := fun k => (Rt i k : ℝ) / 2

noncomputable def crv (i : Fin 48) : Module.Dual ℝ V := cv (fun k => (Ct i k : ℝ))

theorem crv_apply (i : Fin 48) (x : V) : crv i x = ∑ k, (Ct i k : ℝ) * x k := cv_apply _ _

theorem rv_inj : Function.Injective rv := by
  intro i j h
  by_contra hne
  obtain ⟨k, hk⟩ := H5 i j hne
  have := congrFun h k
  simp only [rv] at this
  apply hk
  exact_mod_cast (by linarith : (Rt i k : ℝ) = Rt j k)

theorem crv_inj : Function.Injective crv := by
  intro i j h
  by_contra hne
  obtain ⟨k, hk⟩ := H5c i j hne
  have := LinearMap.congr_fun h (Pi.single k 1)
  simp only [crv_apply] at this
  simp [Pi.single_apply] at this
  exact hk (by exact_mod_cast this)

theorem pair_eq (i j : Fin 48) : crv j (rv i) = ((∑ m, Rt i m * Ct j m : ℤ) : ℝ) / 2 := by
  rw [crv_apply]; simp only [rv]; push_cast
  rw [Finset.sum_div]; congr 1; funext m; ring

noncomputable def P : RootPairing (Fin 48) ℝ V (Module.Dual ℝ V) where
  toLinearMap := Module.Dual.eval ℝ V
  root := ⟨rv, rv_inj⟩
  coroot := ⟨crv, crv_inj⟩
  root_coroot_two i := by
    simp only [Function.Embedding.coeFn_mk, Module.Dual.eval_apply]
    rw [pair_eq, H1]; norm_num
  reflectionPerm i := ⟨Sg i, Sg i, H4 i, H4 i⟩
  reflectionPerm_root i j := by
    simp only [Function.Embedding.coeFn_mk, Module.Dual.eval_apply, Equiv.coe_fn_mk]
    rw [pair_eq]
    funext k
    have h := H2 i j k
    have h' : ((2 * Rt (Sg i j) k : ℤ) : ℝ) = ((2 * Rt j k - (∑ m, Rt j m * Ct i m) * Rt i k : ℤ) : ℝ) := by
      rw [h]
    simp only [rv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at h' ⊢
    linear_combination (-1/4 : ℝ) * h'
  reflectionPerm_coroot i j := by
    simp only [Function.Embedding.coeFn_mk, Module.Dual.eval_apply, Equiv.coe_fn_mk]
    rw [pair_eq]
    apply LinearMap.ext
    intro x
    have h : ∀ k, ((2 * Ct (Sg i j) k : ℤ) : ℝ) =
        ((2 * Ct j k - (∑ m, Rt i m * Ct j m) * Ct i k : ℤ) : ℝ) := fun k => by rw [H3 i j k]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, crv_apply, smul_eq_mul, Fin.sum_univ_four]
    push_cast at h0 h1 h2 h3 ⊢
    simp only [Fin.sum_univ_four] at h0 h1 h2 h3 ⊢
    linear_combination (-1/2 : ℝ) * (x 0 * h0 + x 1 * h1 + x 2 * h2 + x 3 * h3)

theorem P_root (i : Fin 48) : P.root i = rv i := rfl
theorem P_coroot (i : Fin 48) : P.coroot i = crv i := rfl

theorem P_pairing (i j : Fin 48) : P.pairing i j = ((∑ m, Rt i m * Ct j m : ℤ) : ℝ) / 2 := by
  rw [RootPairing.pairing]
  simp only [RootPairing.root', P_root, P_coroot]
  exact pair_eq i j

instance P_cryst : P.IsCrystallographic where
  exists_value i j := by
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (H6 i j)
    refine ⟨q, ?_⟩
    rw [P_pairing, hq]; push_cast; simp

instance P_red : P.IsReduced where
  eq_or_eq_neg i j h := by
    rcases H7 i j with h1 | h1 | ⟨k, l, hkl⟩
    · left; funext k; simp [P_root, rv, h1 k]
    · right; funext k; simp [P_root, rv, h1 k]; ring
    · exfalso
      apply h
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have ek := congrFun hst k
      have el := congrFun hst l
      simp only [P_root, rv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ek el
      have hD : ((Rt i k * Rt j l - Rt i l * Rt j k : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hkl
      push_cast at hD
      have hs : s * ((Rt i k : ℝ) * Rt j l - Rt i l * Rt j k) = 0 := by
        linear_combination (2 * (Rt j l : ℝ)) * ek - (2 * (Rt j k : ℝ)) * el
      have ht : t * ((Rt i k : ℝ) * Rt j l - Rt i l * Rt j k) = 0 := by
        linear_combination (2 * (Rt i k : ℝ)) * el - (2 * (Rt i l : ℝ)) * ek
      exact ⟨(mul_eq_zero.mp hs).resolve_right hD, (mul_eq_zero.mp ht).resolve_right hD⟩

theorem mem_cl {X : Type*} [AddCommGroup X] [Module ℝ X] (S : Set X) (w : Fin 4 → X)
    (hw : ∀ a, w a ∈ S) (c : Fin 4 → ℤ) (hc : ∀ a, 0 ≤ c a) (v : X)
    (hv : v = ∑ a, (c a : ℝ) • w a) : v ∈ AddSubmonoid.closure S := by
  rw [hv]
  apply AddSubmonoid.sum_mem
  intro a _
  have : (c a : ℝ) • w a = (c a).toNat • w a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (hc a)).symm
  rw [this]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (hw a)) _

theorem root_comb (i : Fin 48) : (Sn i : ℝ) • rv i = ∑ a, (Cf i a : ℝ) • rv (sm a) := by
  funext k
  have h' : ((Sn i * Rt i k : ℤ) : ℝ) = ((∑ a, Cf i a * Rt (sm a) k : ℤ) : ℝ) := by rw [H8 i k]
  push_cast at h'
  simp only [rv, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.sum_univ_four] at h' ⊢
  linear_combination h' / 2

theorem coroot_comb (i : Fin 48) : (Sn i : ℝ) • crv i = ∑ a, (Cfc i a : ℝ) • crv (sm a) := by
  apply LinearMap.ext
  intro x
  have h : ∀ k, ((Sn i * Ct i k : ℤ) : ℝ) = ((∑ a, Cfc i a * Ct (sm a) k : ℤ) : ℝ) := fun k => by
    rw [H8c i k]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  push_cast at h0 h1 h2 h3
  simp only [Fin.sum_univ_four] at h0 h1 h2 h3 ⊢
  simp only [LinearMap.add_apply, LinearMap.smul_apply, crv_apply, smul_eq_mul,
    Fin.sum_univ_four] at ⊢
  linear_combination x 0 * h0 + x 1 * h1 + x 2 * h2 + x 3 * h3

theorem sm_mem : ∀ a, sm a ∈ ({0, 1, 2, 3} : Finset (Fin 48)) := by decide

noncomputable def b : P.Base where
  support := {0, 1, 2, 3}
  linearIndepOn_root := by
    rw [linearIndepOn_finset_iff]
    intro f hf
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, Fin.reduceEq, or_self, not_false_eq_true] at hf
    have e0 := congrFun hf 0
    have e1 := congrFun hf 1
    have e2 := congrFun hf 2
    have e3 := congrFun hf 3
    simp [P_root, rv, Rt] at e0 e1 e2 e3
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> linarith
  linearIndepOn_coroot := by
    rw [linearIndepOn_finset_iff]
    intro f hf
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, Fin.reduceEq, or_self, not_false_eq_true] at hf
    have e : ∀ k : Fin 4, (f 0 • P.coroot 0 + (f 1 • P.coroot 1 + (f 2 • P.coroot 2 + f 3 • P.coroot 3)))
        (Pi.single k 1) = 0 := fun k => by rw [hf]; rfl
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    simp [P_coroot, crv_apply, Ct, Fin.sum_univ_four, Pi.single_apply] at e0 e1 e2 e3
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> linarith
  root_mem_or_neg_mem i := by
    have hw : ∀ a, P.root (sm a) ∈ P.root '' (({0, 1, 2, 3} : Finset (Fin 48)) : Set (Fin 48)) :=
      fun a => ⟨sm a, by exact_mod_cast sm_mem a, rfl⟩
    rcases H10 i with hs | hs
    · left
      refine mem_cl _ _ hw (Cf i) (fun a => (H9 i a).1) _ ?_
      have := root_comb i
      rw [hs] at this; simpa [P_root, P_coroot, neg_smul, one_smul] using this
    · right
      refine mem_cl _ _ hw (Cf i) (fun a => (H9 i a).1) _ ?_
      have := root_comb i
      rw [hs] at this; simpa [P_root, P_coroot, neg_smul, one_smul] using this
  coroot_mem_or_neg_mem i := by
    have hw : ∀ a, P.coroot (sm a) ∈ P.coroot '' (({0, 1, 2, 3} : Finset (Fin 48)) : Set (Fin 48)) :=
      fun a => ⟨sm a, by exact_mod_cast sm_mem a, rfl⟩
    rcases H10 i with hs | hs
    · left
      refine mem_cl _ _ hw (Cfc i) (fun a => (H9 i a).2) _ ?_
      have := coroot_comb i
      rw [hs] at this; simpa [P_root, P_coroot, neg_smul, one_smul] using this
    · right
      refine mem_cl _ _ hw (Cfc i) (fun a => (H9 i a).2) _ ?_
      have := coroot_comb i
      rw [hs] at this
      show -crv i = ∑ a, (Cfc i a : ℝ) • crv (sm a)
      rw [← this, Int.cast_neg, Int.cast_one]
      apply LinearMap.ext; intro x; simp

theorem P_coroot'_apply (i : Fin 48) (x : V) : P.coroot' i x = crv i x := rfl

theorem val (j : Fin 48) : P.coroot' j (rv 0 + (2 : ℝ) • rv 1 + (2 : ℝ) • rv 2) =
    ((∑ m, Rt 0 m * Ct j m : ℤ) : ℝ) / 2 + 2 * (((∑ m, Rt 1 m * Ct j m : ℤ) : ℝ) / 2) +
      2 * (((∑ m, Rt 2 m * Ct j m : ℤ) : ℝ) / 2) := by
  rw [P_coroot'_apply, map_add, map_add, map_smul, map_smul, pair_eq, pair_eq, pair_eq, smul_eq_mul,
    smul_eq_mul]

set_option maxRecDepth 100000 in
theorem G : (∑ m, Rt 0 m * Ct 0 m = 4) ∧ (∑ m, Rt 1 m * Ct 0 m = -2) ∧ (∑ m, Rt 2 m * Ct 0 m = 0) ∧
    (∑ m, Rt 0 m * Ct 1 m = -2) ∧ (∑ m, Rt 1 m * Ct 1 m = 4) ∧ (∑ m, Rt 2 m * Ct 1 m = -2) ∧
    (∑ m, Rt 0 m * Ct 2 m = 0) ∧ (∑ m, Rt 1 m * Ct 2 m = -4) ∧ (∑ m, Rt 2 m * Ct 2 m = 4) ∧
    (∑ m, Rt 0 m * Ct 3 m = 0) ∧ (∑ m, Rt 1 m * Ct 3 m = 0) ∧ (∑ m, Rt 2 m * Ct 3 m = -2) := by
  decide +kernel

end E15d

open E15d in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294278.main) := by
  intro h
  have key := h (Fin 48) V (Module.Dual ℝ V) P b {0, 1, 2} 1 (rv 0 + (2 : ℝ) • rv 1 + (2 : ℝ) • rv 2)
    (by decide) (by decide) ?_ ?_ 3 (by decide)
  · obtain ⟨-, -, -, -, -, -, -, -, -, g10, g11, g12⟩ := G
    rw [val, g10, g11, g12] at key
    norm_num at key
  · apply Submodule.add_mem
    · apply Submodule.add_mem
      · exact Submodule.subset_span ⟨0, by simp, rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, by simp, rfl⟩)
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -, -, -⟩ := G
    rcases hi with rfl | rfl | rfl
    · rw [val, g1, g2, g3]; norm_num
    · rw [val, g4, g5, g6]; norm_num
    · rw [val, g7, g8, g9]; norm_num; decide
