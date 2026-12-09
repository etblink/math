import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ChunkDecoder

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52.Bucket41Real7
open FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A

def s9_0raw : String := "02015608045636487a36906e3720983aa0a73b10a73c608f3d088f56a068"
def s9_0records : List OccupationRecord := [
  (590337, -42), (591876, -42), (603720, -6), (603792, -18), (603936, 24),
  (604832, 39), (604944, 39), (605280, 15), (605448, 15), (612000, -24)
]

theorem s9_0eq : decodedGlobal 9 s9_0raw = s9_0records := by
  decide +kernel

#print axioms s9_0eq

def s9_1raw : String := "5710685a48985a90505b20985c50685c886866608f67088f6a50a76a88a7"
def s9_1records : List OccupationRecord := [
  (612112, -24), (612936, 24), (613008, -48), (613152, 24), (613456, -24),
  (613512, -24), (616032, 15), (616200, 15), (617040, 39), (617096, 39)
]

theorem s9_1eq : decodedGlobal 9 s9_1raw = s9_1records := by
  decide +kernel

#print axioms s9_1eq

def s9_2raw : String := "6c48986c906e6d207a96427a96817a9a44869b01b09c84509d027aa6417a"
def s9_2records : List OccupationRecord := [
  (617544, 24), (617616, -18), (617760, -6), (628290, -6), (628353, -6),
  (629316, 6), (629505, 48), (629892, -48), (630018, -6), (632385, -6)
]

theorem s9_2eq : decodedGlobal 9 s9_2raw = s9_2records := by
  decide +kernel

#print axioms s9_2eq

def s9_3raw : String := "a6826ea70498aa84a7ab02a7ac448fad018fc68459c7026eca4171ca8268"
def s9_3records : List OccupationRecord := [
  (632450, -18), (632580, 24), (633476, 39), (633602, 39), (633924, 15),
  (634113, 15), (640644, -39), (640770, -18), (641601, -15), (641666, -24)
]

theorem s9_3eq : decodedGlobal 9 s9_3raw = s9_3records := by
  decide +kernel

#print axioms s9_3eq

def s9_4raw : String := "cb04a7cc427acc818ffed06bff6095"
def s9_4records : List OccupationRecord := [
  (641796, 39), (642114, -6), (642177, 15), (655056, -21), (655200, 21)
]

theorem s9_4eq : decodedGlobal 9 s9_4raw = s9_4records := by
  decide +kernel

#print axioms s9_4eq

def s9_4rawTail : String := s9_4raw
def s9_4recordTail : List OccupationRecord := s9_4records

theorem s9_4tail_eq : decodedGlobal 9 s9_4rawTail = s9_4recordTail := s9_4eq

#print axioms s9_4tail_eq

def s9_3rawTail : String := s9_3raw ++ s9_4rawTail
def s9_3recordTail : List OccupationRecord := s9_3records ++ s9_4recordTail

theorem s9_3tail_eq : decodedGlobal 9 s9_3rawTail = s9_3recordTail := by
  exact (decodedGlobal_append 9 s9_3raw s9_4rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s9_3eq s9_4tail_eq)

#print axioms s9_3tail_eq

def s9_2rawTail : String := s9_2raw ++ s9_3rawTail
def s9_2recordTail : List OccupationRecord := s9_2records ++ s9_3recordTail

theorem s9_2tail_eq : decodedGlobal 9 s9_2rawTail = s9_2recordTail := by
  exact (decodedGlobal_append 9 s9_2raw s9_3rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s9_2eq s9_3tail_eq)

#print axioms s9_2tail_eq

def s9_1rawTail : String := s9_1raw ++ s9_2rawTail
def s9_1recordTail : List OccupationRecord := s9_1records ++ s9_2recordTail

theorem s9_1tail_eq : decodedGlobal 9 s9_1rawTail = s9_1recordTail := by
  exact (decodedGlobal_append 9 s9_1raw s9_2rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s9_1eq s9_2tail_eq)

#print axioms s9_1tail_eq

def s9_0rawTail : String := s9_0raw ++ s9_1rawTail
def s9_0recordTail : List OccupationRecord := s9_0records ++ s9_1recordTail

theorem s9_0tail_eq : decodedGlobal 9 s9_0rawTail = s9_0recordTail := by
  exact (decodedGlobal_append 9 s9_0raw s9_1rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s9_0eq s9_1tail_eq)

#print axioms s9_0tail_eq

theorem source9_raw : (seedBlocks[9]?.getD "") = s9_0rawTail := by
  decide +kernel

#print axioms source9_raw

def source9 : List OccupationRecord := s9_0recordTail

theorem source9_eq : globalBlockRecords 9 = source9 :=
  (decodedGlobal_source 9).trans
    ((congrArg (decodedGlobal 9) source9_raw).trans s9_0tail_eq)

#print axioms source9_eq

end FCP.BFSSFixed52.Bucket41Real7
