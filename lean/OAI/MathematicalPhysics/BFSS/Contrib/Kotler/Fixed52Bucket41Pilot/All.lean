import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.Fixed52Bucket41Pilot.Rows0
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.Fixed52Bucket41Pilot.Rows1
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.Fixed52Bucket41Pilot.Rows2
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.Fixed52Bucket41Pilot.Rows3
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.Fixed52Bucket41Pilot.Rows4
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.Fixed52Bucket41Pilot.Rows5

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52.Bucket41Real7
open FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A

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
    rowPhaseRecords (globalBlockRecords (sourceBucket 7 (j,e) 41)) 7 (j,e)
      (phaseReal (residualPhase 7 (j,e))) = rowTable j e := by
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

def literalRows : List (ℕ × ℤ) :=
  (List.finRange 24).flatMap fun j =>
    (List.finRange 2).flatMap fun e => rowTable j e

theorem bucket41Real7_source : bucketPhaseRecords 41 7 phaseReal = literalRows := by
  unfold bucketPhaseRecords literalRows
  simp only [rowTable_source]

#print axioms bucket41Real7_source

end FCP.BFSSFixed52.Bucket41Real7
