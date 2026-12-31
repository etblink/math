import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange
import diagnostics.Fixed52Generated.P7R000Range
import diagnostics.Fixed52Generated.P7R004Range
import diagnostics.Fixed52Generated.P7R008Range
import diagnostics.Fixed52Generated.P7R012Range
import diagnostics.Fixed52Generated.P7R016Range
import diagnostics.Fixed52Generated.P7R020Range
import diagnostics.Fixed52Generated.P7R024Range
import diagnostics.Fixed52Generated.P7R028Range
import diagnostics.Fixed52Generated.P7R032Range
import diagnostics.Fixed52Generated.P7R036Range
import diagnostics.Fixed52Generated.P7R040Range
import diagnostics.Fixed52Generated.P7R044Range
import diagnostics.Fixed52Generated.P7R048Range
import diagnostics.Fixed52Generated.P7R052Range
import diagnostics.Fixed52Generated.P7R056Range
import diagnostics.Fixed52Generated.P7R060Range
import diagnostics.Fixed52Generated.P7R064Range
import diagnostics.Fixed52Generated.P7R068Range
import diagnostics.Fixed52Generated.P7R072Range
import diagnostics.Fixed52Generated.P7R076Range
import diagnostics.Fixed52Generated.P7R080Range
import diagnostics.Fixed52Generated.P7R084Range
import diagnostics.Fixed52Generated.P7R088Range
import diagnostics.Fixed52Generated.P7R092Range
import diagnostics.Fixed52Generated.P7R096Range
import diagnostics.Fixed52Generated.P7R100Range
import diagnostics.Fixed52Generated.P7R104Range
import diagnostics.Fixed52Generated.P7R108Range
import diagnostics.Fixed52Generated.P7R112Range
import diagnostics.Fixed52Generated.P7R116Range
import diagnostics.Fixed52Generated.P7R120Range
import diagnostics.Fixed52Generated.P7R124Range
import diagnostics.Fixed52Generated.P7R128Range
import diagnostics.Fixed52Generated.P7R132Range
import diagnostics.Fixed52Generated.P7R136Range
import diagnostics.Fixed52Generated.P7R140Range
import diagnostics.Fixed52Generated.P7R144Range
import diagnostics.Fixed52Generated.P7R148Range
import diagnostics.Fixed52Generated.P7R152Range
import diagnostics.Fixed52Generated.P7R156Range
import diagnostics.Fixed52Generated.P7R160Range
import diagnostics.Fixed52Generated.P7R164Range
import diagnostics.Fixed52Generated.P7R168Range
import diagnostics.Fixed52Generated.P7R172Range
import diagnostics.Fixed52Generated.P7R176Range
import diagnostics.Fixed52Generated.P7R180Range
import diagnostics.Fixed52Generated.P7R184Range
import diagnostics.Fixed52Generated.P7R188Range
import diagnostics.Fixed52Generated.P7R192Range
import diagnostics.Fixed52Generated.P7R196Range
import diagnostics.Fixed52Generated.P7R200Range
import diagnostics.Fixed52Generated.P7R204Range
import diagnostics.Fixed52Generated.P7R208Range
import diagnostics.Fixed52Generated.P7R212Range
import diagnostics.Fixed52Generated.P7R216Range
import diagnostics.Fixed52Generated.P7R220Range
import diagnostics.Fixed52Generated.P7R224Range
import diagnostics.Fixed52Generated.P7R228Range
import diagnostics.Fixed52Generated.P7R232Range
import diagnostics.Fixed52Generated.P7R236Range
import diagnostics.Fixed52Generated.P7R240Range
import diagnostics.Fixed52Generated.P7R244Range
import diagnostics.Fixed52Generated.P7R248Range
import diagnostics.Fixed52Generated.P7R252Range

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G

theorem global_plane7_range0_8 : ActiveBucketRange 7 0 8 :=
  activeBucketRange_join 7 0 4 8
    FCP.BFSSFixed52Independent.Generated.P7R000.range_zero FCP.BFSSFixed52Independent.Generated.P7R004.range_zero

theorem global_plane7_range8_16 : ActiveBucketRange 7 8 16 :=
  activeBucketRange_join 7 8 12 16
    FCP.BFSSFixed52Independent.Generated.P7R008.range_zero FCP.BFSSFixed52Independent.Generated.P7R012.range_zero

theorem global_plane7_range16_24 : ActiveBucketRange 7 16 24 :=
  activeBucketRange_join 7 16 20 24
    FCP.BFSSFixed52Independent.Generated.P7R016.range_zero FCP.BFSSFixed52Independent.Generated.P7R020.range_zero

theorem global_plane7_range24_32 : ActiveBucketRange 7 24 32 :=
  activeBucketRange_join 7 24 28 32
    FCP.BFSSFixed52Independent.Generated.P7R024.range_zero FCP.BFSSFixed52Independent.Generated.P7R028.range_zero

theorem global_plane7_range32_40 : ActiveBucketRange 7 32 40 :=
  activeBucketRange_join 7 32 36 40
    FCP.BFSSFixed52Independent.Generated.P7R032.range_zero FCP.BFSSFixed52Independent.Generated.P7R036.range_zero

theorem global_plane7_range40_48 : ActiveBucketRange 7 40 48 :=
  activeBucketRange_join 7 40 44 48
    FCP.BFSSFixed52Independent.Generated.P7R040.range_zero FCP.BFSSFixed52Independent.Generated.P7R044.range_zero

theorem global_plane7_range48_56 : ActiveBucketRange 7 48 56 :=
  activeBucketRange_join 7 48 52 56
    FCP.BFSSFixed52Independent.Generated.P7R048.range_zero FCP.BFSSFixed52Independent.Generated.P7R052.range_zero

theorem global_plane7_range56_64 : ActiveBucketRange 7 56 64 :=
  activeBucketRange_join 7 56 60 64
    FCP.BFSSFixed52Independent.Generated.P7R056.range_zero FCP.BFSSFixed52Independent.Generated.P7R060.range_zero

theorem global_plane7_range64_72 : ActiveBucketRange 7 64 72 :=
  activeBucketRange_join 7 64 68 72
    FCP.BFSSFixed52Independent.Generated.P7R064.range_zero FCP.BFSSFixed52Independent.Generated.P7R068.range_zero

theorem global_plane7_range72_80 : ActiveBucketRange 7 72 80 :=
  activeBucketRange_join 7 72 76 80
    FCP.BFSSFixed52Independent.Generated.P7R072.range_zero FCP.BFSSFixed52Independent.Generated.P7R076.range_zero

theorem global_plane7_range80_88 : ActiveBucketRange 7 80 88 :=
  activeBucketRange_join 7 80 84 88
    FCP.BFSSFixed52Independent.Generated.P7R080.range_zero FCP.BFSSFixed52Independent.Generated.P7R084.range_zero

theorem global_plane7_range88_96 : ActiveBucketRange 7 88 96 :=
  activeBucketRange_join 7 88 92 96
    FCP.BFSSFixed52Independent.Generated.P7R088.range_zero FCP.BFSSFixed52Independent.Generated.P7R092.range_zero

theorem global_plane7_range96_104 : ActiveBucketRange 7 96 104 :=
  activeBucketRange_join 7 96 100 104
    FCP.BFSSFixed52Independent.Generated.P7R096.range_zero FCP.BFSSFixed52Independent.Generated.P7R100.range_zero

theorem global_plane7_range104_112 : ActiveBucketRange 7 104 112 :=
  activeBucketRange_join 7 104 108 112
    FCP.BFSSFixed52Independent.Generated.P7R104.range_zero FCP.BFSSFixed52Independent.Generated.P7R108.range_zero

theorem global_plane7_range112_120 : ActiveBucketRange 7 112 120 :=
  activeBucketRange_join 7 112 116 120
    FCP.BFSSFixed52Independent.Generated.P7R112.range_zero FCP.BFSSFixed52Independent.Generated.P7R116.range_zero

theorem global_plane7_range120_128 : ActiveBucketRange 7 120 128 :=
  activeBucketRange_join 7 120 124 128
    FCP.BFSSFixed52Independent.Generated.P7R120.range_zero FCP.BFSSFixed52Independent.Generated.P7R124.range_zero

theorem global_plane7_range128_136 : ActiveBucketRange 7 128 136 :=
  activeBucketRange_join 7 128 132 136
    FCP.BFSSFixed52Independent.Generated.P7R128.range_zero FCP.BFSSFixed52Independent.Generated.P7R132.range_zero

theorem global_plane7_range136_144 : ActiveBucketRange 7 136 144 :=
  activeBucketRange_join 7 136 140 144
    FCP.BFSSFixed52Independent.Generated.P7R136.range_zero FCP.BFSSFixed52Independent.Generated.P7R140.range_zero

theorem global_plane7_range144_152 : ActiveBucketRange 7 144 152 :=
  activeBucketRange_join 7 144 148 152
    FCP.BFSSFixed52Independent.Generated.P7R144.range_zero FCP.BFSSFixed52Independent.Generated.P7R148.range_zero

theorem global_plane7_range152_160 : ActiveBucketRange 7 152 160 :=
  activeBucketRange_join 7 152 156 160
    FCP.BFSSFixed52Independent.Generated.P7R152.range_zero FCP.BFSSFixed52Independent.Generated.P7R156.range_zero

theorem global_plane7_range160_168 : ActiveBucketRange 7 160 168 :=
  activeBucketRange_join 7 160 164 168
    FCP.BFSSFixed52Independent.Generated.P7R160.range_zero FCP.BFSSFixed52Independent.Generated.P7R164.range_zero

theorem global_plane7_range168_176 : ActiveBucketRange 7 168 176 :=
  activeBucketRange_join 7 168 172 176
    FCP.BFSSFixed52Independent.Generated.P7R168.range_zero FCP.BFSSFixed52Independent.Generated.P7R172.range_zero

theorem global_plane7_range176_184 : ActiveBucketRange 7 176 184 :=
  activeBucketRange_join 7 176 180 184
    FCP.BFSSFixed52Independent.Generated.P7R176.range_zero FCP.BFSSFixed52Independent.Generated.P7R180.range_zero

theorem global_plane7_range184_192 : ActiveBucketRange 7 184 192 :=
  activeBucketRange_join 7 184 188 192
    FCP.BFSSFixed52Independent.Generated.P7R184.range_zero FCP.BFSSFixed52Independent.Generated.P7R188.range_zero

theorem global_plane7_range192_200 : ActiveBucketRange 7 192 200 :=
  activeBucketRange_join 7 192 196 200
    FCP.BFSSFixed52Independent.Generated.P7R192.range_zero FCP.BFSSFixed52Independent.Generated.P7R196.range_zero

theorem global_plane7_range200_208 : ActiveBucketRange 7 200 208 :=
  activeBucketRange_join 7 200 204 208
    FCP.BFSSFixed52Independent.Generated.P7R200.range_zero FCP.BFSSFixed52Independent.Generated.P7R204.range_zero

theorem global_plane7_range208_216 : ActiveBucketRange 7 208 216 :=
  activeBucketRange_join 7 208 212 216
    FCP.BFSSFixed52Independent.Generated.P7R208.range_zero FCP.BFSSFixed52Independent.Generated.P7R212.range_zero

theorem global_plane7_range216_224 : ActiveBucketRange 7 216 224 :=
  activeBucketRange_join 7 216 220 224
    FCP.BFSSFixed52Independent.Generated.P7R216.range_zero FCP.BFSSFixed52Independent.Generated.P7R220.range_zero

theorem global_plane7_range224_232 : ActiveBucketRange 7 224 232 :=
  activeBucketRange_join 7 224 228 232
    FCP.BFSSFixed52Independent.Generated.P7R224.range_zero FCP.BFSSFixed52Independent.Generated.P7R228.range_zero

theorem global_plane7_range232_240 : ActiveBucketRange 7 232 240 :=
  activeBucketRange_join 7 232 236 240
    FCP.BFSSFixed52Independent.Generated.P7R232.range_zero FCP.BFSSFixed52Independent.Generated.P7R236.range_zero

theorem global_plane7_range240_248 : ActiveBucketRange 7 240 248 :=
  activeBucketRange_join 7 240 244 248
    FCP.BFSSFixed52Independent.Generated.P7R240.range_zero FCP.BFSSFixed52Independent.Generated.P7R244.range_zero

theorem global_plane7_range248_256 : ActiveBucketRange 7 248 256 :=
  activeBucketRange_join 7 248 252 256
    FCP.BFSSFixed52Independent.Generated.P7R248.range_zero FCP.BFSSFixed52Independent.Generated.P7R252.range_zero

theorem global_plane7_range0_16 : ActiveBucketRange 7 0 16 :=
  activeBucketRange_join 7 0 8 16
    global_plane7_range0_8 global_plane7_range8_16

theorem global_plane7_range16_32 : ActiveBucketRange 7 16 32 :=
  activeBucketRange_join 7 16 24 32
    global_plane7_range16_24 global_plane7_range24_32

theorem global_plane7_range32_48 : ActiveBucketRange 7 32 48 :=
  activeBucketRange_join 7 32 40 48
    global_plane7_range32_40 global_plane7_range40_48

theorem global_plane7_range48_64 : ActiveBucketRange 7 48 64 :=
  activeBucketRange_join 7 48 56 64
    global_plane7_range48_56 global_plane7_range56_64

theorem global_plane7_range64_80 : ActiveBucketRange 7 64 80 :=
  activeBucketRange_join 7 64 72 80
    global_plane7_range64_72 global_plane7_range72_80

theorem global_plane7_range80_96 : ActiveBucketRange 7 80 96 :=
  activeBucketRange_join 7 80 88 96
    global_plane7_range80_88 global_plane7_range88_96

theorem global_plane7_range96_112 : ActiveBucketRange 7 96 112 :=
  activeBucketRange_join 7 96 104 112
    global_plane7_range96_104 global_plane7_range104_112

theorem global_plane7_range112_128 : ActiveBucketRange 7 112 128 :=
  activeBucketRange_join 7 112 120 128
    global_plane7_range112_120 global_plane7_range120_128

theorem global_plane7_range128_144 : ActiveBucketRange 7 128 144 :=
  activeBucketRange_join 7 128 136 144
    global_plane7_range128_136 global_plane7_range136_144

theorem global_plane7_range144_160 : ActiveBucketRange 7 144 160 :=
  activeBucketRange_join 7 144 152 160
    global_plane7_range144_152 global_plane7_range152_160

theorem global_plane7_range160_176 : ActiveBucketRange 7 160 176 :=
  activeBucketRange_join 7 160 168 176
    global_plane7_range160_168 global_plane7_range168_176

theorem global_plane7_range176_192 : ActiveBucketRange 7 176 192 :=
  activeBucketRange_join 7 176 184 192
    global_plane7_range176_184 global_plane7_range184_192

theorem global_plane7_range192_208 : ActiveBucketRange 7 192 208 :=
  activeBucketRange_join 7 192 200 208
    global_plane7_range192_200 global_plane7_range200_208

theorem global_plane7_range208_224 : ActiveBucketRange 7 208 224 :=
  activeBucketRange_join 7 208 216 224
    global_plane7_range208_216 global_plane7_range216_224

theorem global_plane7_range224_240 : ActiveBucketRange 7 224 240 :=
  activeBucketRange_join 7 224 232 240
    global_plane7_range224_232 global_plane7_range232_240

theorem global_plane7_range240_256 : ActiveBucketRange 7 240 256 :=
  activeBucketRange_join 7 240 248 256
    global_plane7_range240_248 global_plane7_range248_256

theorem global_plane7_range0_32 : ActiveBucketRange 7 0 32 :=
  activeBucketRange_join 7 0 16 32
    global_plane7_range0_16 global_plane7_range16_32

theorem global_plane7_range32_64 : ActiveBucketRange 7 32 64 :=
  activeBucketRange_join 7 32 48 64
    global_plane7_range32_48 global_plane7_range48_64

theorem global_plane7_range64_96 : ActiveBucketRange 7 64 96 :=
  activeBucketRange_join 7 64 80 96
    global_plane7_range64_80 global_plane7_range80_96

theorem global_plane7_range96_128 : ActiveBucketRange 7 96 128 :=
  activeBucketRange_join 7 96 112 128
    global_plane7_range96_112 global_plane7_range112_128

theorem global_plane7_range128_160 : ActiveBucketRange 7 128 160 :=
  activeBucketRange_join 7 128 144 160
    global_plane7_range128_144 global_plane7_range144_160

theorem global_plane7_range160_192 : ActiveBucketRange 7 160 192 :=
  activeBucketRange_join 7 160 176 192
    global_plane7_range160_176 global_plane7_range176_192

theorem global_plane7_range192_224 : ActiveBucketRange 7 192 224 :=
  activeBucketRange_join 7 192 208 224
    global_plane7_range192_208 global_plane7_range208_224

theorem global_plane7_range224_256 : ActiveBucketRange 7 224 256 :=
  activeBucketRange_join 7 224 240 256
    global_plane7_range224_240 global_plane7_range240_256

theorem global_plane7_range0_64 : ActiveBucketRange 7 0 64 :=
  activeBucketRange_join 7 0 32 64
    global_plane7_range0_32 global_plane7_range32_64

theorem global_plane7_range64_128 : ActiveBucketRange 7 64 128 :=
  activeBucketRange_join 7 64 96 128
    global_plane7_range64_96 global_plane7_range96_128

theorem global_plane7_range128_192 : ActiveBucketRange 7 128 192 :=
  activeBucketRange_join 7 128 160 192
    global_plane7_range128_160 global_plane7_range160_192

theorem global_plane7_range192_256 : ActiveBucketRange 7 192 256 :=
  activeBucketRange_join 7 192 224 256
    global_plane7_range192_224 global_plane7_range224_256

theorem global_plane7_range0_128 : ActiveBucketRange 7 0 128 :=
  activeBucketRange_join 7 0 64 128
    global_plane7_range0_64 global_plane7_range64_128

theorem global_plane7_range128_256 : ActiveBucketRange 7 128 256 :=
  activeBucketRange_join 7 128 192 256
    global_plane7_range128_192 global_plane7_range192_256

theorem global_plane7_range0_256 : ActiveBucketRange 7 0 256 :=
  activeBucketRange_join 7 0 128 256
    global_plane7_range0_128 global_plane7_range128_256

#print axioms global_plane7_range0_256

end
end FCP.BFSSFixed52Independent
