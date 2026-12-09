import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ByteParity

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52.ByteP4B000
open FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A

def row00 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source4 (0,0) (18,0) (-1)

theorem row00_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (0,0) 0)) 4 (0,0)
      (phaseReal (residualPhase 4 (0,0))) = row00 := by
  have hs : sourceBucket 4 (0,0) 0 = 4 := by decide +kernel
  have hq : arithmeticPartner 4 (0,0) = (18,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (0,0) * phaseReal (residualPhase 4 (0,0)) = -1 := by decide +kernel
  unfold row00
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source4_eq, hq, hw]

#print axioms row00_eq

def row01 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source4 (0,1) (18,1) (-1)

theorem row01_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (0,1) 0)) 4 (0,1)
      (phaseReal (residualPhase 4 (0,1))) = row01 := by
  have hs : sourceBucket 4 (0,1) 0 = 4 := by decide +kernel
  have hq : arithmeticPartner 4 (0,1) = (18,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (0,1) * phaseReal (residualPhase 4 (0,1)) = -1 := by decide +kernel
  unfold row01
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source4_eq, hq, hw]

#print axioms row01_eq

def row02 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source8 (1,0) (19,0) (-1)

theorem row02_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (1,0) 0)) 4 (1,0)
      (phaseReal (residualPhase 4 (1,0))) = row02 := by
  have hs : sourceBucket 4 (1,0) 0 = 8 := by decide +kernel
  have hq : arithmeticPartner 4 (1,0) = (19,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (1,0) * phaseReal (residualPhase 4 (1,0)) = -1 := by decide +kernel
  unfold row02
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source8_eq, hq, hw]

#print axioms row02_eq

def row03 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source8 (1,1) (19,1) (-1)

theorem row03_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (1,1) 0)) 4 (1,1)
      (phaseReal (residualPhase 4 (1,1))) = row03 := by
  have hs : sourceBucket 4 (1,1) 0 = 8 := by decide +kernel
  have hq : arithmeticPartner 4 (1,1) = (19,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (1,1) * phaseReal (residualPhase 4 (1,1)) = -1 := by decide +kernel
  unfold row03
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source8_eq, hq, hw]

#print axioms row03_eq

def row04 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source16 (2,0) (20,0) (-1)

theorem row04_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (2,0) 0)) 4 (2,0)
      (phaseReal (residualPhase 4 (2,0))) = row04 := by
  have hs : sourceBucket 4 (2,0) 0 = 16 := by decide +kernel
  have hq : arithmeticPartner 4 (2,0) = (20,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (2,0) * phaseReal (residualPhase 4 (2,0)) = -1 := by decide +kernel
  unfold row04
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source16_eq, hq, hw]

#print axioms row04_eq

def row05 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source16 (2,1) (20,1) (-1)

theorem row05_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (2,1) 0)) 4 (2,1)
      (phaseReal (residualPhase 4 (2,1))) = row05 := by
  have hs : sourceBucket 4 (2,1) 0 = 16 := by decide +kernel
  have hq : arithmeticPartner 4 (2,1) = (20,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (2,1) * phaseReal (residualPhase 4 (2,1)) = -1 := by decide +kernel
  unfold row05
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source16_eq, hq, hw]

#print axioms row05_eq

def row06 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source32 (3,0) (21,0) (-1)

theorem row06_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (3,0) 0)) 4 (3,0)
      (phaseReal (residualPhase 4 (3,0))) = row06 := by
  have hs : sourceBucket 4 (3,0) 0 = 32 := by decide +kernel
  have hq : arithmeticPartner 4 (3,0) = (21,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (3,0) * phaseReal (residualPhase 4 (3,0)) = -1 := by decide +kernel
  unfold row06
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source32_eq, hq, hw]

#print axioms row06_eq

def row07 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source32 (3,1) (21,1) (-1)

theorem row07_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (3,1) 0)) 4 (3,1)
      (phaseReal (residualPhase 4 (3,1))) = row07 := by
  have hs : sourceBucket 4 (3,1) 0 = 32 := by decide +kernel
  have hq : arithmeticPartner 4 (3,1) = (21,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (3,1) * phaseReal (residualPhase 4 (3,1)) = -1 := by decide +kernel
  unfold row07
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source32_eq, hq, hw]

#print axioms row07_eq

def row08 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source64 (4,0) (22,0) (-1)

theorem row08_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (4,0) 0)) 4 (4,0)
      (phaseReal (residualPhase 4 (4,0))) = row08 := by
  have hs : sourceBucket 4 (4,0) 0 = 64 := by decide +kernel
  have hq : arithmeticPartner 4 (4,0) = (22,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (4,0) * phaseReal (residualPhase 4 (4,0)) = -1 := by decide +kernel
  unfold row08
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source64_eq, hq, hw]

#print axioms row08_eq

def row09 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source64 (4,1) (22,1) (-1)

theorem row09_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (4,1) 0)) 4 (4,1)
      (phaseReal (residualPhase 4 (4,1))) = row09 := by
  have hs : sourceBucket 4 (4,1) 0 = 64 := by decide +kernel
  have hq : arithmeticPartner 4 (4,1) = (22,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (4,1) * phaseReal (residualPhase 4 (4,1)) = -1 := by decide +kernel
  unfold row09
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source64_eq, hq, hw]

#print axioms row09_eq

def row10 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source128 (5,0) (23,0) (-1)

theorem row10_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (5,0) 0)) 4 (5,0)
      (phaseReal (residualPhase 4 (5,0))) = row10 := by
  have hs : sourceBucket 4 (5,0) 0 = 128 := by decide +kernel
  have hq : arithmeticPartner 4 (5,0) = (23,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (5,0) * phaseReal (residualPhase 4 (5,0)) = -1 := by decide +kernel
  unfold row10
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source128_eq, hq, hw]

#print axioms row10_eq

def row11 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source128 (5,1) (23,1) (-1)

theorem row11_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (5,1) 0)) 4 (5,1)
      (phaseReal (residualPhase 4 (5,1))) = row11 := by
  have hs : sourceBucket 4 (5,1) 0 = 128 := by decide +kernel
  have hq : arithmeticPartner 4 (5,1) = (23,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (5,1) * phaseReal (residualPhase 4 (5,1)) = -1 := by decide +kernel
  unfold row11
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source128_eq, hq, hw]

#print axioms row11_eq

def row12 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (6,0) (12,0) (1)

theorem row12_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (6,0) 0)) 4 (6,0)
      (phaseReal (residualPhase 4 (6,0))) = row12 := by
  have hs : sourceBucket 4 (6,0) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (6,0) = (12,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (6,0) * phaseReal (residualPhase 4 (6,0)) = 1 := by decide +kernel
  unfold row12
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row12_eq

def row13 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (6,1) (12,1) (1)

theorem row13_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (6,1) 0)) 4 (6,1)
      (phaseReal (residualPhase 4 (6,1))) = row13 := by
  have hs : sourceBucket 4 (6,1) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (6,1) = (12,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (6,1) * phaseReal (residualPhase 4 (6,1)) = 1 := by decide +kernel
  unfold row13
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row13_eq

def row14 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (7,0) (13,0) (1)

theorem row14_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (7,0) 0)) 4 (7,0)
      (phaseReal (residualPhase 4 (7,0))) = row14 := by
  have hs : sourceBucket 4 (7,0) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (7,0) = (13,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (7,0) * phaseReal (residualPhase 4 (7,0)) = 1 := by decide +kernel
  unfold row14
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row14_eq

def row15 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (7,1) (13,1) (1)

theorem row15_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (7,1) 0)) 4 (7,1)
      (phaseReal (residualPhase 4 (7,1))) = row15 := by
  have hs : sourceBucket 4 (7,1) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (7,1) = (13,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (7,1) * phaseReal (residualPhase 4 (7,1)) = 1 := by decide +kernel
  unfold row15
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row15_eq

def row16 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (8,0) (14,0) (1)

theorem row16_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (8,0) 0)) 4 (8,0)
      (phaseReal (residualPhase 4 (8,0))) = row16 := by
  have hs : sourceBucket 4 (8,0) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (8,0) = (14,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (8,0) * phaseReal (residualPhase 4 (8,0)) = 1 := by decide +kernel
  unfold row16
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row16_eq

def row17 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (8,1) (14,1) (1)

theorem row17_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (8,1) 0)) 4 (8,1)
      (phaseReal (residualPhase 4 (8,1))) = row17 := by
  have hs : sourceBucket 4 (8,1) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (8,1) = (14,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (8,1) * phaseReal (residualPhase 4 (8,1)) = 1 := by decide +kernel
  unfold row17
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row17_eq

def row18 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (9,0) (15,0) (1)

theorem row18_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (9,0) 0)) 4 (9,0)
      (phaseReal (residualPhase 4 (9,0))) = row18 := by
  have hs : sourceBucket 4 (9,0) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (9,0) = (15,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (9,0) * phaseReal (residualPhase 4 (9,0)) = 1 := by decide +kernel
  unfold row18
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row18_eq

def row19 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (9,1) (15,1) (1)

theorem row19_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (9,1) 0)) 4 (9,1)
      (phaseReal (residualPhase 4 (9,1))) = row19 := by
  have hs : sourceBucket 4 (9,1) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (9,1) = (15,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (9,1) * phaseReal (residualPhase 4 (9,1)) = 1 := by decide +kernel
  unfold row19
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row19_eq

def row20 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source1 (10,0) (16,0) (1)

theorem row20_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (10,0) 0)) 4 (10,0)
      (phaseReal (residualPhase 4 (10,0))) = row20 := by
  have hs : sourceBucket 4 (10,0) 0 = 1 := by decide +kernel
  have hq : arithmeticPartner 4 (10,0) = (16,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (10,0) * phaseReal (residualPhase 4 (10,0)) = 1 := by decide +kernel
  unfold row20
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source1_eq, hq, hw]

#print axioms row20_eq

def row21 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source1 (10,1) (16,1) (1)

theorem row21_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (10,1) 0)) 4 (10,1)
      (phaseReal (residualPhase 4 (10,1))) = row21 := by
  have hs : sourceBucket 4 (10,1) 0 = 1 := by decide +kernel
  have hq : arithmeticPartner 4 (10,1) = (16,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (10,1) * phaseReal (residualPhase 4 (10,1)) = 1 := by decide +kernel
  unfold row21
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source1_eq, hq, hw]

#print axioms row21_eq

def row22 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source2 (11,0) (17,0) (1)

theorem row22_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (11,0) 0)) 4 (11,0)
      (phaseReal (residualPhase 4 (11,0))) = row22 := by
  have hs : sourceBucket 4 (11,0) 0 = 2 := by decide +kernel
  have hq : arithmeticPartner 4 (11,0) = (17,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (11,0) * phaseReal (residualPhase 4 (11,0)) = 1 := by decide +kernel
  unfold row22
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source2_eq, hq, hw]

#print axioms row22_eq

def row23 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source2 (11,1) (17,1) (1)

theorem row23_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (11,1) 0)) 4 (11,1)
      (phaseReal (residualPhase 4 (11,1))) = row23 := by
  have hs : sourceBucket 4 (11,1) 0 = 2 := by decide +kernel
  have hq : arithmeticPartner 4 (11,1) = (17,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (11,1) * phaseReal (residualPhase 4 (11,1)) = 1 := by decide +kernel
  unfold row23
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source2_eq, hq, hw]

#print axioms row23_eq

def row24 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (12,0) (6,0) (-1)

theorem row24_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (12,0) 0)) 4 (12,0)
      (phaseReal (residualPhase 4 (12,0))) = row24 := by
  have hs : sourceBucket 4 (12,0) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (12,0) = (6,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (12,0) * phaseReal (residualPhase 4 (12,0)) = -1 := by decide +kernel
  unfold row24
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row24_eq

def row25 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (12,1) (6,1) (-1)

theorem row25_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (12,1) 0)) 4 (12,1)
      (phaseReal (residualPhase 4 (12,1))) = row25 := by
  have hs : sourceBucket 4 (12,1) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (12,1) = (6,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (12,1) * phaseReal (residualPhase 4 (12,1)) = -1 := by decide +kernel
  unfold row25
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row25_eq

def row26 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (13,0) (7,0) (-1)

theorem row26_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (13,0) 0)) 4 (13,0)
      (phaseReal (residualPhase 4 (13,0))) = row26 := by
  have hs : sourceBucket 4 (13,0) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (13,0) = (7,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (13,0) * phaseReal (residualPhase 4 (13,0)) = -1 := by decide +kernel
  unfold row26
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row26_eq

def row27 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (13,1) (7,1) (-1)

theorem row27_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (13,1) 0)) 4 (13,1)
      (phaseReal (residualPhase 4 (13,1))) = row27 := by
  have hs : sourceBucket 4 (13,1) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (13,1) = (7,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (13,1) * phaseReal (residualPhase 4 (13,1)) = -1 := by decide +kernel
  unfold row27
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row27_eq

def row28 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (14,0) (8,0) (-1)

theorem row28_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (14,0) 0)) 4 (14,0)
      (phaseReal (residualPhase 4 (14,0))) = row28 := by
  have hs : sourceBucket 4 (14,0) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (14,0) = (8,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (14,0) * phaseReal (residualPhase 4 (14,0)) = -1 := by decide +kernel
  unfold row28
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row28_eq

def row29 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (14,1) (8,1) (-1)

theorem row29_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (14,1) 0)) 4 (14,1)
      (phaseReal (residualPhase 4 (14,1))) = row29 := by
  have hs : sourceBucket 4 (14,1) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (14,1) = (8,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (14,1) * phaseReal (residualPhase 4 (14,1)) = -1 := by decide +kernel
  unfold row29
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row29_eq

def row30 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (15,0) (9,0) (-1)

theorem row30_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (15,0) 0)) 4 (15,0)
      (phaseReal (residualPhase 4 (15,0))) = row30 := by
  have hs : sourceBucket 4 (15,0) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (15,0) = (9,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (15,0) * phaseReal (residualPhase 4 (15,0)) = -1 := by decide +kernel
  unfold row30
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row30_eq

def row31 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source0 (15,1) (9,1) (-1)

theorem row31_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (15,1) 0)) 4 (15,1)
      (phaseReal (residualPhase 4 (15,1))) = row31 := by
  have hs : sourceBucket 4 (15,1) 0 = 0 := by decide +kernel
  have hq : arithmeticPartner 4 (15,1) = (9,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (15,1) * phaseReal (residualPhase 4 (15,1)) = -1 := by decide +kernel
  unfold row31
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source0_eq, hq, hw]

#print axioms row31_eq

def row32 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source1 (16,0) (10,0) (-1)

theorem row32_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (16,0) 0)) 4 (16,0)
      (phaseReal (residualPhase 4 (16,0))) = row32 := by
  have hs : sourceBucket 4 (16,0) 0 = 1 := by decide +kernel
  have hq : arithmeticPartner 4 (16,0) = (10,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (16,0) * phaseReal (residualPhase 4 (16,0)) = -1 := by decide +kernel
  unfold row32
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source1_eq, hq, hw]

#print axioms row32_eq

def row33 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source1 (16,1) (10,1) (-1)

theorem row33_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (16,1) 0)) 4 (16,1)
      (phaseReal (residualPhase 4 (16,1))) = row33 := by
  have hs : sourceBucket 4 (16,1) 0 = 1 := by decide +kernel
  have hq : arithmeticPartner 4 (16,1) = (10,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (16,1) * phaseReal (residualPhase 4 (16,1)) = -1 := by decide +kernel
  unfold row33
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source1_eq, hq, hw]

#print axioms row33_eq

def row34 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source2 (17,0) (11,0) (-1)

theorem row34_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (17,0) 0)) 4 (17,0)
      (phaseReal (residualPhase 4 (17,0))) = row34 := by
  have hs : sourceBucket 4 (17,0) 0 = 2 := by decide +kernel
  have hq : arithmeticPartner 4 (17,0) = (11,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (17,0) * phaseReal (residualPhase 4 (17,0)) = -1 := by decide +kernel
  unfold row34
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source2_eq, hq, hw]

#print axioms row34_eq

def row35 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source2 (17,1) (11,1) (-1)

theorem row35_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (17,1) 0)) 4 (17,1)
      (phaseReal (residualPhase 4 (17,1))) = row35 := by
  have hs : sourceBucket 4 (17,1) 0 = 2 := by decide +kernel
  have hq : arithmeticPartner 4 (17,1) = (11,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (17,1) * phaseReal (residualPhase 4 (17,1)) = -1 := by decide +kernel
  unfold row35
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source2_eq, hq, hw]

#print axioms row35_eq

def row36 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source4 (18,0) (0,0) (1)

theorem row36_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (18,0) 0)) 4 (18,0)
      (phaseReal (residualPhase 4 (18,0))) = row36 := by
  have hs : sourceBucket 4 (18,0) 0 = 4 := by decide +kernel
  have hq : arithmeticPartner 4 (18,0) = (0,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (18,0) * phaseReal (residualPhase 4 (18,0)) = 1 := by decide +kernel
  unfold row36
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source4_eq, hq, hw]

#print axioms row36_eq

def row37 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source4 (18,1) (0,1) (1)

theorem row37_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (18,1) 0)) 4 (18,1)
      (phaseReal (residualPhase 4 (18,1))) = row37 := by
  have hs : sourceBucket 4 (18,1) 0 = 4 := by decide +kernel
  have hq : arithmeticPartner 4 (18,1) = (0,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (18,1) * phaseReal (residualPhase 4 (18,1)) = 1 := by decide +kernel
  unfold row37
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source4_eq, hq, hw]

#print axioms row37_eq

def row38 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source8 (19,0) (1,0) (1)

theorem row38_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (19,0) 0)) 4 (19,0)
      (phaseReal (residualPhase 4 (19,0))) = row38 := by
  have hs : sourceBucket 4 (19,0) 0 = 8 := by decide +kernel
  have hq : arithmeticPartner 4 (19,0) = (1,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (19,0) * phaseReal (residualPhase 4 (19,0)) = 1 := by decide +kernel
  unfold row38
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source8_eq, hq, hw]

#print axioms row38_eq

def row39 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source8 (19,1) (1,1) (1)

theorem row39_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (19,1) 0)) 4 (19,1)
      (phaseReal (residualPhase 4 (19,1))) = row39 := by
  have hs : sourceBucket 4 (19,1) 0 = 8 := by decide +kernel
  have hq : arithmeticPartner 4 (19,1) = (1,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (19,1) * phaseReal (residualPhase 4 (19,1)) = 1 := by decide +kernel
  unfold row39
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source8_eq, hq, hw]

#print axioms row39_eq

def row40 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source16 (20,0) (2,0) (1)

theorem row40_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (20,0) 0)) 4 (20,0)
      (phaseReal (residualPhase 4 (20,0))) = row40 := by
  have hs : sourceBucket 4 (20,0) 0 = 16 := by decide +kernel
  have hq : arithmeticPartner 4 (20,0) = (2,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (20,0) * phaseReal (residualPhase 4 (20,0)) = 1 := by decide +kernel
  unfold row40
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source16_eq, hq, hw]

#print axioms row40_eq

def row41 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source16 (20,1) (2,1) (1)

theorem row41_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (20,1) 0)) 4 (20,1)
      (phaseReal (residualPhase 4 (20,1))) = row41 := by
  have hs : sourceBucket 4 (20,1) 0 = 16 := by decide +kernel
  have hq : arithmeticPartner 4 (20,1) = (2,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (20,1) * phaseReal (residualPhase 4 (20,1)) = 1 := by decide +kernel
  unfold row41
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source16_eq, hq, hw]

#print axioms row41_eq

def row42 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source32 (21,0) (3,0) (1)

theorem row42_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (21,0) 0)) 4 (21,0)
      (phaseReal (residualPhase 4 (21,0))) = row42 := by
  have hs : sourceBucket 4 (21,0) 0 = 32 := by decide +kernel
  have hq : arithmeticPartner 4 (21,0) = (3,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (21,0) * phaseReal (residualPhase 4 (21,0)) = 1 := by decide +kernel
  unfold row42
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source32_eq, hq, hw]

#print axioms row42_eq

def row43 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source32 (21,1) (3,1) (1)

theorem row43_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (21,1) 0)) 4 (21,1)
      (phaseReal (residualPhase 4 (21,1))) = row43 := by
  have hs : sourceBucket 4 (21,1) 0 = 32 := by decide +kernel
  have hq : arithmeticPartner 4 (21,1) = (3,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (21,1) * phaseReal (residualPhase 4 (21,1)) = 1 := by decide +kernel
  unfold row43
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source32_eq, hq, hw]

#print axioms row43_eq

def row44 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source64 (22,0) (4,0) (1)

theorem row44_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (22,0) 0)) 4 (22,0)
      (phaseReal (residualPhase 4 (22,0))) = row44 := by
  have hs : sourceBucket 4 (22,0) 0 = 64 := by decide +kernel
  have hq : arithmeticPartner 4 (22,0) = (4,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (22,0) * phaseReal (residualPhase 4 (22,0)) = 1 := by decide +kernel
  unfold row44
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source64_eq, hq, hw]

#print axioms row44_eq

def row45 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source64 (22,1) (4,1) (1)

theorem row45_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (22,1) 0)) 4 (22,1)
      (phaseReal (residualPhase 4 (22,1))) = row45 := by
  have hs : sourceBucket 4 (22,1) 0 = 64 := by decide +kernel
  have hq : arithmeticPartner 4 (22,1) = (4,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (22,1) * phaseReal (residualPhase 4 (22,1)) = 1 := by decide +kernel
  unfold row45
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source64_eq, hq, hw]

#print axioms row45_eq

def row46 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source128 (23,0) (5,0) (1)

theorem row46_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (23,0) 0)) 4 (23,0)
      (phaseReal (residualPhase 4 (23,0))) = row46 := by
  have hs : sourceBucket 4 (23,0) 0 = 128 := by decide +kernel
  have hq : arithmeticPartner 4 (23,0) = (5,0) := by decide +kernel
  have hw : arithmeticRowSign 4 (23,0) * phaseReal (residualPhase 4 (23,0)) = 1 := by decide +kernel
  unfold row46
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source128_eq, hq, hw]

#print axioms row46_eq

def row47 : List (ℕ × ℤ) :=
  byteRow Bucket0Real7.source128 (23,1) (5,1) (1)

theorem row47_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (23,1) 0)) 4 (23,1)
      (phaseReal (residualPhase 4 (23,1))) = row47 := by
  have hs : sourceBucket 4 (23,1) 0 = 128 := by decide +kernel
  have hq : arithmeticPartner 4 (23,1) = (5,1) := by decide +kernel
  have hw : arithmeticRowSign 4 (23,1) * phaseReal (residualPhase 4 (23,1)) = 1 := by decide +kernel
  unfold row47
  rw [rowPhaseRecords_eq_byteRow, hs, Bucket0Real7.source128_eq, hq, hw]

#print axioms row47_eq

def rowTable : Fin 24 → Fin 2 → List (ℕ × ℤ) :=
  ![
    ![row00, row01],
    ![row02, row03],
    ![row04, row05],
    ![row06, row07],
    ![row08, row09],
    ![row10, row11],
    ![row12, row13],
    ![row14, row15],
    ![row16, row17],
    ![row18, row19],
    ![row20, row21],
    ![row22, row23],
    ![row24, row25],
    ![row26, row27],
    ![row28, row29],
    ![row30, row31],
    ![row32, row33],
    ![row34, row35],
    ![row36, row37],
    ![row38, row39],
    ![row40, row41],
    ![row42, row43],
    ![row44, row45],
    ![row46, row47]
  ]

theorem rowTable_source (j : Fin 24) (e : Fin 2) :
    rowPhaseRecords (globalBlockRecords (sourceBucket 4 (j,e) 0)) 4 (j,e)
      (phaseReal (residualPhase 4 (j,e))) = rowTable j e := by
  fin_cases j <;> fin_cases e
  · exact row00_eq
  · exact row01_eq
  · exact row02_eq
  · exact row03_eq
  · exact row04_eq
  · exact row05_eq
  · exact row06_eq
  · exact row07_eq
  · exact row08_eq
  · exact row09_eq
  · exact row10_eq
  · exact row11_eq
  · exact row12_eq
  · exact row13_eq
  · exact row14_eq
  · exact row15_eq
  · exact row16_eq
  · exact row17_eq
  · exact row18_eq
  · exact row19_eq
  · exact row20_eq
  · exact row21_eq
  · exact row22_eq
  · exact row23_eq
  · exact row24_eq
  · exact row25_eq
  · exact row26_eq
  · exact row27_eq
  · exact row28_eq
  · exact row29_eq
  · exact row30_eq
  · exact row31_eq
  · exact row32_eq
  · exact row33_eq
  · exact row34_eq
  · exact row35_eq
  · exact row36_eq
  · exact row37_eq
  · exact row38_eq
  · exact row39_eq
  · exact row40_eq
  · exact row41_eq
  · exact row42_eq
  · exact row43_eq
  · exact row44_eq
  · exact row45_eq
  · exact row46_eq
  · exact row47_eq

#print axioms rowTable_source

def byteRows : List (ℕ × ℤ) :=
  (List.finRange 24).flatMap fun j =>
    (List.finRange 2).flatMap fun e => rowTable j e

theorem bucket_source : bucketPhaseRecords 0 4 phaseReal = byteRows := by
  unfold bucketPhaseRecords byteRows
  simp only [rowTable_source]

#print axioms bucket_source

end FCP.BFSSFixed52.ByteP4B000
