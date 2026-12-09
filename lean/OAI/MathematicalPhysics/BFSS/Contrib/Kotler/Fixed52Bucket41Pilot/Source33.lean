import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ChunkDecoder

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52.Bucket41Real7
open FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A

def s33_0raw : String := "00426b00816b32d07a3360b034c87a35a07a39488639905052e071535059"
def s33_0records : List OccupationRecord := [
  (2162754, -21), (2162817, -21), (2175696, -6), (2175840, 48), (2176200, -6),
  (2176416, -6), (2177352, 6), (2177424, -48), (2183904, -15), (2184016, -39)
]

theorem s33_0eq : decodedGlobal 33 s33_0raw = s33_0records := by
  decide +kernel

#print axioms s33_0eq

def s33_1raw : String := "53886855486e5590a758c88659a0716348a763905964e07a65506865886e"
def s33_1records : List OccupationRecord := [
  (2184072, -24), (2184520, -18), (2184592, 39), (2185416, 6), (2185632, -15),
  (2188104, 39), (2188176, -39), (2188512, -6), (2188624, -24), (2188680, -18)
]

theorem s33_1eq : decodedGlobal 33 s33_1raw = s33_1records := by
  decide +kernel

#print axioms s33_1eq

def s33_2raw : String := "68d08f69607192c16e93845994c27a95447198c498994271998159a2c27a"
def s33_2records : List OccupationRecord := [
  (2189520, 15), (2189664, -15), (2200257, -18), (2200452, -39), (2200770, -6),
  (2200900, -15), (2201796, 24), (2201922, -15), (2201985, -39), (2204354, -6)
]

theorem s33_2eq : decodedGlobal 33 s33_2raw = s33_2records := by
  decide +kernel

#print axioms s33_2eq

def s33_3raw : String := "a344b0a4c17aa5847aa94186a98250c2c459c34271c38198c54186c5828f"
def s33_3records : List OccupationRecord := [
  (2204484, 48), (2204865, -6), (2205060, -6), (2206017, 6), (2206082, -48),
  (2212548, -39), (2212674, -15), (2212737, 24), (2213185, 6), (2213250, 15)
]

theorem s33_3eq : decodedGlobal 33 s33_3raw = s33_3records := by
  decide +kernel

#print axioms s33_3eq

def s33_4raw : String := "c8c16ec98459f7c895fde095"
def s33_4records : List OccupationRecord := [
  (2214081, -18), (2214276, -39), (2226120, 21), (2227680, 21)
]

theorem s33_4eq : decodedGlobal 33 s33_4raw = s33_4records := by
  decide +kernel

#print axioms s33_4eq

def s33_4rawTail : String := s33_4raw
def s33_4recordTail : List OccupationRecord := s33_4records

theorem s33_4tail_eq : decodedGlobal 33 s33_4rawTail = s33_4recordTail := s33_4eq

#print axioms s33_4tail_eq

def s33_3rawTail : String := s33_3raw ++ s33_4rawTail
def s33_3recordTail : List OccupationRecord := s33_3records ++ s33_4recordTail

theorem s33_3tail_eq : decodedGlobal 33 s33_3rawTail = s33_3recordTail := by
  exact (decodedGlobal_append 33 s33_3raw s33_4rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s33_3eq s33_4tail_eq)

#print axioms s33_3tail_eq

def s33_2rawTail : String := s33_2raw ++ s33_3rawTail
def s33_2recordTail : List OccupationRecord := s33_2records ++ s33_3recordTail

theorem s33_2tail_eq : decodedGlobal 33 s33_2rawTail = s33_2recordTail := by
  exact (decodedGlobal_append 33 s33_2raw s33_3rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s33_2eq s33_3tail_eq)

#print axioms s33_2tail_eq

def s33_1rawTail : String := s33_1raw ++ s33_2rawTail
def s33_1recordTail : List OccupationRecord := s33_1records ++ s33_2recordTail

theorem s33_1tail_eq : decodedGlobal 33 s33_1rawTail = s33_1recordTail := by
  exact (decodedGlobal_append 33 s33_1raw s33_2rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s33_1eq s33_2tail_eq)

#print axioms s33_1tail_eq

def s33_0rawTail : String := s33_0raw ++ s33_1rawTail
def s33_0recordTail : List OccupationRecord := s33_0records ++ s33_1recordTail

theorem s33_0tail_eq : decodedGlobal 33 s33_0rawTail = s33_0recordTail := by
  exact (decodedGlobal_append 33 s33_0raw s33_1rawTail (by decide +kernel)).trans
    (congrArg₂ List.append s33_0eq s33_1tail_eq)

#print axioms s33_0tail_eq

theorem source33_raw : (seedBlocks[33]?.getD "") = s33_0rawTail := by
  decide +kernel

#print axioms source33_raw

def source33 : List OccupationRecord := s33_0recordTail

theorem source33_eq : globalBlockRecords 33 = source33 :=
  (decodedGlobal_source 33).trans
    ((congrArg (decodedGlobal 33) source33_raw).trans s33_0tail_eq)

#print axioms source33_eq

end FCP.BFSSFixed52.Bucket41Real7
